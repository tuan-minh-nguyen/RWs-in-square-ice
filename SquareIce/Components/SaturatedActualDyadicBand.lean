import SquareIce.Components.FullPlaneActualGeometry
import SquareIce.Components.BandMoments

/-!
# Seed-saturated actual component bands and dyadic exhaustion

A marked family containing every odd face is invariant under even translations
up to a literal relabelling of its indices. Thus its zero-on-infinite actual
band is covariant without an extra fixed-family identification.

The dyadic scales `2^n / 2` exhaust every radius at least one. We prove the
cover and its uniqueness, and construct uniformly bounded even-covariant bands
on a supplied full-plane law. Only a.s. finiteness at each odd seed is asked;
no finite-global-range or all-environment component-finiteness field is used.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce
namespace ComponentBandBridge

open Components ComponentTranslation InfiniteVolume

noncomputable section

/-- The complete set of permissible complementary-component seeds. -/
abbrev OddFaceIndex := {x : Lattice // OddFace x}

namespace AEActualBandData

variable {D : StationaryModel} {ι κ : Type*}

/-- Relabel an almost-everywhere actual marked family along an equivalence. -/
def reindex (B : AEActualBandData D ι) (e : κ ≃ ι) : AEActualBandData D κ where
  seed j := B.seed (e j)
  oddSeed j := B.oddSeed (e j)
  seed_injective := B.seed_injective.comp e.injective
  scale := B.scale
  finiteComponent_ae j := B.finiteComponent_ae (e j)

@[simp] lemma reindex_seed (B : AEActualBandData D ι) (e : κ ≃ ι) (j : κ) :
    (B.reindex e).seed j = B.seed (e j) := rfl

@[simp] lemma reindex_scale (B : AEActualBandData D ι) (e : κ ≃ ι) :
    (B.reindex e).scale = B.scale := rfl

/-- Reindexing maps the finite active fibre bijectively to the original one. -/
lemma components_reindex (B : AEActualBandData D ι) (e : κ ≃ ι)
    (x : Lattice) (ω : Environment) :
    ((B.reindex e).components x ω).map e.toEmbedding = B.components x ω := by
  classical
  ext i
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    apply B.mem_components.mpr
    exact (B.reindex e).mem_components.mp hj
  · intro hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    apply (B.reindex e).mem_components.mpr
    have hi' := B.mem_components.mp hi
    simpa only [IsActiveAt, reindex_seed, reindex_scale,
      Equiv.apply_symm_apply] using hi'

/-- The literal signed zero-on-infinite band is invariant under relabelling. -/
theorem value_reindex (B : AEActualBandData D ι) (e : κ ≃ ι)
    (x : Lattice) (ω : Environment) :
    (B.reindex e).value x ω = B.value x ω := by
  classical
  unfold value
  rw [← B.components_reindex e x ω, Finset.sum_map]
  rfl

/-- A.s. finite components at every odd face, on the supplied full-plane law. -/
def saturated (D : StationaryModel) (scale : ℝ)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) : AEActualBandData D OddFaceIndex where
  seed i := i.1
  oddSeed i := i.2
  seed_injective := Subtype.coe_injective
  scale := scale
  finiteComponent_ae := hfinite

@[simp] lemma saturated_seed (D : StationaryModel) (scale : ℝ)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (i : OddFaceIndex) :
    (saturated D scale hfinite).seed i = i.1 := rfl

/-- The defining geometric property of a family marked at every odd face. -/
def IsSeedSaturated (B : AEActualBandData D OddFaceIndex) : Prop :=
  ∀ i, B.seed i = i.1

lemma saturated_isSeedSaturated (D : StationaryModel) (scale : ℝ)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    (saturated D scale hfinite).IsSeedSaturated :=
  fun _ => rfl

/-- Constructor from the literal per-component DKKLM radius tail at every odd
face.  The tail remains an input on the supplied full-plane law. -/
noncomputable def saturatedOfDKKLMRadiusTail (D : StationaryModel)
    (scale C β : ℝ) (hβ : 0 < β)
    (htail : ∀ (i : OddFaceIndex) (L : ℝ), 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
          componentRadiusTop (normalizedHeight ω) i.1} ≤
        ENNReal.ofReal (C * L ^ (-β))) : AEActualBandData D OddFaceIndex :=
  ofDKKLMRadiusTail D (fun i : OddFaceIndex => i.1) (fun i => i.2)
    Subtype.coe_injective scale C β hβ htail

lemma saturatedOfDKKLMRadiusTail_isSeedSaturated (D : StationaryModel)
    (scale C β : ℝ) (hβ : 0 < β)
    (htail : ∀ (i : OddFaceIndex) (L : ℝ), 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
          componentRadiusTop (normalizedHeight ω) i.1} ≤
        ENNReal.ofReal (C * L ^ (-β))) :
    (saturatedOfDKKLMRadiusTail D scale C β hβ htail).IsSeedSaturated :=
  fun _ => rfl

/-- Translation by an even vector is a permutation of all odd faces. -/
def oddFaceTranslate (z : Lattice) (hz : EvenFace z) :
    OddFaceIndex ≃ OddFaceIndex where
  toFun i := ⟨i.1 - z, ActualBandData.oddFace_sub_of_even i.2 hz⟩
  invFun i := ⟨i.1 + z, (oddFace_add_iff hz).2 i.2⟩
  left_inv i := by apply Subtype.ext; simp
  right_inv i := by apply Subtype.ext; simp

/-- Seed saturation turns shifted-seed covariance into covariance of one band. -/
theorem value_translate_of_isSeedSaturated
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (z : Lattice) (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    B.value x (translate z ω) = B.value (x + z) ω := by
  let e := oddFaceTranslate z hz
  have hreindex : B.reindex e = B.shiftedSeeds z hz := by
    cases B with
    | mk seed oddSeed seed_injective scale finiteComponent_ae =>
      simp only [reindex, shiftedSeeds, e, oddFaceTranslate]
      congr 1
      funext i
      change ∀ j, seed j = j.1 at hs
      change seed (e i) = seed i - z
      rw [hs (e i), hs i]
      rfl
  calc
    B.value x (translate z ω) = (B.reindex e).value x (translate z ω) :=
      (B.value_reindex e x (translate z ω)).symm
    _ = (B.shiftedSeeds z hz).value x (translate z ω) := by rw [hreindex]
    _ = B.value (x + z) ω := B.value_shiftedSeeds_translate z hz x ω

end AEActualBandData

/-- Bounded measurable data covariant under even translations. Odd translations
still require the checkerboard phase and are deliberately not asserted here. -/
structure BoundedEvenCovariantFaceField where
  toFun : Environment → Lattice → ℝ
  measurable_toFun : ∀ x, Measurable (fun ω => toFun ω x)
  bound : ℝ
  norm_le : ∀ ω x, ‖toFun ω x‖ ≤ bound
  covariant : ∀ z, EvenFace z → ∀ ω x,
    toFun (translate z ω) x = toFun ω (x + z)

namespace AEActualBandData

variable {D : StationaryModel}

/-- Every seed-saturated actual band supplies bounded even-covariant data. -/
noncomputable def toBoundedEvenCovariantFaceField
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated) :
    BoundedEvenCovariantFaceField where
  toFun ω x := B.value x ω
  measurable_toFun := B.measurable_value
  bound := B.sameScaleValueBound
  norm_le := fun ω x => B.norm_value_le_sameScaleValueBound x ω
  covariant z hz ω x := B.value_translate_of_isSeedSaturated hs z hz x ω

@[simp] lemma toBoundedEvenCovariantFaceField_apply
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (ω : Environment) (x : Lattice) :
    (B.toBoundedEvenCovariantFaceField hs).toFun ω x = B.value x ω := rfl

end AEActualBandData

/-- Lower endpoint of the `n`-th band `(2^n/2, 2^n]`.  The zeroth band is
`(1/2,1]`, so the minimum possible radius one is not lost at a strict endpoint. -/
def dyadicScale (n : ℕ) : ℝ := (2 : ℝ) ^ n / 2

lemma dyadicScale_pos (n : ℕ) : 0 < dyadicScale n := by
  unfold dyadicScale
  positivity

@[simp] lemma two_mul_dyadicScale (n : ℕ) :
    2 * dyadicScale n = (2 : ℝ) ^ n := by
  unfold dyadicScale
  ring

@[simp] lemma dyadicScale_zero : dyadicScale 0 = 1 / 2 := by
  norm_num [dyadicScale]

@[simp] lemma dyadicScale_succ (n : ℕ) :
    dyadicScale (n + 1) = (2 : ℝ) ^ n := by
  simp [dyadicScale, pow_succ]

lemma strictMono_dyadicScale : StrictMono dyadicScale := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [dyadicScale_succ]
  have h : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  unfold dyadicScale
  linarith

lemma two_mul_dyadicScale_eq_succ (n : ℕ) :
    2 * dyadicScale n = dyadicScale (n + 1) := by
  rw [two_mul_dyadicScale, dyadicScale_succ]

/-- Every actual component radius lies in exactly one of these bands. -/
theorem exists_mem_dyadicScale {r : ℝ} (hr : 1 ≤ r) :
    ∃ n, dyadicScale n < r ∧ r ≤ 2 * dyadicScale n := by
  by_cases hr1 : r = 1
  · subst r
    exact ⟨0, by norm_num [dyadicScale], by norm_num [dyadicScale]⟩
  have hrlt : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
  obtain ⟨j, hj⟩ := BandMoments.exists_mem_dyadicInterval hr
  by_cases hj0 : j = 0
  · subst j
    refine ⟨1, ?_, ?_⟩
    · simpa [dyadicScale] using hrlt
    · simpa [dyadicScale] using (BandMoments.mem_dyadicInterval_zero.mp hj).2
  · refine ⟨j + 1, ?_, ?_⟩
    · simpa only [dyadicScale_succ] using
        (BandMoments.mem_dyadicInterval_of_ne_zero hj0).mp hj |>.1
    · have hu := (BandMoments.mem_dyadicInterval_of_ne_zero hj0).mp hj |>.2
      simpa only [dyadicScale_succ, pow_succ, mul_comm] using hu

/-- The half-open dyadic bands are pairwise disjoint at every radius. -/
theorem mem_dyadicScale_unique {r : ℝ} {m n : ℕ}
    (hm : dyadicScale m < r ∧ r ≤ 2 * dyadicScale m)
    (hn : dyadicScale n < r ∧ r ≤ 2 * dyadicScale n) : m = n := by
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · have hle : dyadicScale (m + 1) ≤ dyadicScale n :=
      strictMono_dyadicScale.monotone (Nat.succ_le_of_lt hmn)
    have heq := two_mul_dyadicScale_eq_succ m
    linarith [hm.2, hn.1]
  · exact hmn
  · have hle : dyadicScale (n + 1) ≤ dyadicScale m :=
      strictMono_dyadicScale.monotone (Nat.succ_le_of_lt hmn)
    have heq := two_mul_dyadicScale_eq_succ n
    linarith [hn.2, hm.1]

namespace AEActualBandData

variable {D : StationaryModel}

/-- The saturated actual band on the `n`-th dyadic radius interval. -/
def dyadicBand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    AEActualBandData D OddFaceIndex :=
  saturated D (dyadicScale n) hfinite

@[simp] lemma dyadicBand_scale (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    (dyadicBand D hfinite n).scale = dyadicScale n := rfl

/-- Each dyadic band has a genuinely different actual scale, while retaining
boundedness and pointwise even covariance. -/
noncomputable def dyadicEvenField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    BoundedEvenCovariantFaceField :=
  (dyadicBand D hfinite n).toBoundedEvenCovariantFaceField
    (saturated_isSeedSaturated D (dyadicScale n) hfinite)

/-- On a finite component, a nonzero actual potential selects its unique
nonempty dyadic band. -/
theorem exists_isActiveAt_dyadicBand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (i x : Lattice) (ω : Environment) (hodd : OddFace i)
    (hC : FiniteComponentAt i ω)
    (hp : componentPotential (normalizedHeight ω) i hC x ≠ 0) :
    ∃ n, (dyadicBand D hfinite n).IsActiveAt ⟨i, hodd⟩ x ω := by
  obtain ⟨n, hl, hu⟩ := exists_mem_dyadicScale (one_le_dualRadius _ _ hC)
  exact ⟨n, hC, hp, hl, hu⟩

/-- Two bands containing the same actual component summand must have the same
index.  This is the disjointness needed for finite-cylinder exhaustion. -/
theorem isActiveAt_dyadicBand_unique (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (i : OddFaceIndex) (x : Lattice) (ω : Environment) {m n : ℕ}
    (hm : (dyadicBand D hfinite m).IsActiveAt i x ω)
    (hn : (dyadicBand D hfinite n).IsActiveAt i x ω) : m = n := by
  obtain ⟨hCm, hpm, hlm, hum⟩ := hm
  obtain ⟨hCn, hpn, hln, hun⟩ := hn
  exact mem_dyadicScale_unique ⟨hlm, hum⟩ ⟨hln, hun⟩

/-- One physical signed component contribution.  Infinite components contribute
zero, exactly as in the almost-everywhere actual band. -/
def saturatedSummand (i : OddFaceIndex) (x : Lattice) (ω : Environment) : ℝ :=
  (oddSpin (normalizedHeight ω) i.1 : ℝ) *
    (componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)

/-- The complete physical signed sum on a finite marked cylinder. -/
def completeCylinder (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ s, saturatedSummand i x ω

/-- One dyadic band restricted to a finite marked cylinder. -/
def dyadicCylinderBand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ s, if (dyadicBand D hfinite n).IsActiveAt i x ω then
    saturatedSummand i x ω else 0

/-- The actual odd spins viewed as a Boolean sign vector on a finite cylinder. -/
def actualSigns (s : Finset OddFaceIndex) (ω : Environment) : s → Bool :=
  fun c => HeightEnsemble.spinBool (oddSpin (normalizedHeight ω) c.1.1)

/-- The complete physical cylinder is exactly the existing full-cylinder
object with its auxiliary signs specialized to the actual odd spins. -/
theorem completeCylinder_eq_fullCylinder {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    completeCylinder s x ω = B.fullCylinder s x (ω, actualSigns s ω) := by
  classical
  rw [completeCylinder, ← Finset.sum_coe_sort]
  unfold fullCylinder ComponentSigns.band
  apply Finset.sum_congr rfl
  intro c _hc
  dsimp only [actualSigns]
  rw [hs c.1, ActualBandData.spin_spinBool
    (oddSpin_eq_or (normalizedHeight ω) c.1.1)]
  unfold saturatedSummand
  ring

/-- The actual `G_n` variation summed through `n = N`, not a fixed tiled-cell
specialization. -/
def dyadicPartialCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), dyadicCylinderBand D hfinite n s x ω

/-- All active bands meeting the finite cylinder have already been included. -/
def CylinderExhausted (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) : Prop :=
  ∀ i ∈ s, ∀ n, (dyadicBand D hfinite n).IsActiveAt i x ω → n ≤ N

/-- If a component has a nonempty band in the partial sum, uniqueness makes its
inner series one single term.  If it has no nonzero physical summand, the
radius-cover theorem shows that the whole series vanishes. -/
lemma sum_range_dyadic_eq_summand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (i : OddFaceIndex) (x : Lattice) (ω : Environment) (N : ℕ)
    (hbound : ∀ n, (dyadicBand D hfinite n).IsActiveAt i x ω → n ≤ N) :
    (∑ n ∈ Finset.range (N + 1),
      if (dyadicBand D hfinite n).IsActiveAt i x ω then
        saturatedSummand i x ω else 0) = saturatedSummand i x ω := by
  classical
  by_cases hex : ∃ n, (dyadicBand D hfinite n).IsActiveAt i x ω
  · obtain ⟨n, hn⟩ := hex
    calc
      (∑ n ∈ Finset.range (N + 1),
        if (dyadicBand D hfinite n).IsActiveAt i x ω then
          saturatedSummand i x ω else 0) =
          if (dyadicBand D hfinite n).IsActiveAt i x ω then
            saturatedSummand i x ω else 0 := by
        apply Finset.sum_eq_single n
        · intro b _hb hbn
          have hb : ¬ (dyadicBand D hfinite b).IsActiveAt i x ω := by
            intro hb
            exact hbn (isActiveAt_dyadicBand_unique D hfinite i x ω hb hn)
          simp [hb]
        · intro hnnot
          exact (hnnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound n hn)))).elim
      _ = saturatedSummand i x ω := if_pos hn
  · have hzero : saturatedSummand i x ω = 0 := by
      unfold saturatedSummand
      have hpzero : componentPotentialOrZero (normalizedHeight ω) i.1 x = 0 := by
        by_contra hp
        have hC := finite_of_componentPotentialOrZero_ne_zero hp
        have hp' : componentPotential (normalizedHeight ω) i.1 hC x ≠ 0 := by
          rwa [componentPotentialOrZero_of_finite hC] at hp
        exact hex (exists_isActiveAt_dyadicBand D hfinite i.1 x ω i.2 hC hp')
      simp [hpzero]
    rw [hzero]
    apply Finset.sum_eq_zero
    intro n _hn
    have hn : ¬ (dyadicBand D hfinite n).IsActiveAt i x ω := by
      intro hn
      exact hex ⟨n, hn⟩
    simp [hn]

/-- Exact finite-cylinder exhaustion: once every active band has been covered,
the dyadic partial field is the complete physical signed field. -/
theorem dyadicPartialCylinder_eq_complete (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment)
    (hex : CylinderExhausted D hfinite N s x ω) :
    dyadicPartialCylinder D hfinite N s x ω = completeCylinder s x ω := by
  classical
  unfold dyadicPartialCylinder dyadicCylinderBand completeCylinder
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  exact sum_range_dyadic_eq_summand D hfinite i x ω N (hex i hi)

/-- The unique active band of a marked component, or zero if there is none. -/
noncomputable def activeBandLevel (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (i : OddFaceIndex) (x : Lattice) (ω : Environment) : ℕ :=
  if h : ∃ n, (dyadicBand D hfinite n).IsActiveAt i x ω then Classical.choose h else 0

lemma activeBandLevel_eq_of_isActiveAt (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (i : OddFaceIndex) (x : Lattice) (ω : Environment) {n : ℕ}
    (hn : (dyadicBand D hfinite n).IsActiveAt i x ω) :
    activeBandLevel D hfinite i x ω = n := by
  classical
  unfold activeBandLevel
  split_ifs with h
  · exact isActiveAt_dyadicBand_unique D hfinite i x ω (Classical.choose_spec h) hn
  · exact (h ⟨n, hn⟩).elim

/-- An explicit finite exhaustion level, obtained by maximizing the unique
active band over the finite marked cylinder. -/
noncomputable def cylinderExhaustionLevel (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) : ℕ :=
  s.sup fun i => activeBandLevel D hfinite i x ω

lemma cylinderExhausted_exhaustionLevel (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    CylinderExhausted D hfinite (cylinderExhaustionLevel D hfinite s x ω) s x ω := by
  intro i hi n hn
  rw [← activeBandLevel_eq_of_isActiveAt D hfinite i x ω hn]
  exact Finset.le_sup (f := fun i => activeBandLevel D hfinite i x ω) hi

/-- Every larger level remains exhausting. -/
lemma CylinderExhausted.mono {D : StationaryModel}
    {hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω}
    {M N : ℕ} {s : Finset OddFaceIndex} {x : Lattice} {ω : Environment}
    (hMN : M ≤ N) (h : CylinderExhausted D hfinite M s x ω) :
    CylinderExhausted D hfinite N s x ω :=
  fun i hi n hn => (h i hi n hn).trans hMN

/-- The actual dyadic finite-cylinder fields stabilize exactly, with no tail or
moment assumption beyond the supplied a.s. finiteness used to build the bands. -/
theorem tendsto_dyadicPartialCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    Tendsto (fun N => dyadicPartialCylinder D hfinite N s x ω) atTop
      (𝓝 (completeCylinder s x ω)) := by
  apply tendsto_atTop_of_eventually_const (i₀ := cylinderExhaustionLevel D hfinite s x ω)
  intro N hN
  exact dyadicPartialCylinder_eq_complete D hfinite N s x ω
    ((cylinderExhausted_exhaustionLevel D hfinite s x ω).mono hN)

/-- Compatibility with Wave 63: the same dyadic approximants converge to the
existing full-cylinder field evaluated at the actual odd-spin signs. -/
theorem tendsto_dyadicPartialCylinder_fullCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    Tendsto (fun N => dyadicPartialCylinder D hfinite N s x ω) atTop
      (𝓝 ((dyadicBand D hfinite 0).fullCylinder s x (ω, actualSigns s ω))) := by
  rw [← completeCylinder_eq_fullCylinder (dyadicBand D hfinite 0)
    (saturated_isSeedSaturated D (dyadicScale 0) hfinite) s x ω]
  exact tendsto_dyadicPartialCylinder D hfinite s x ω

end AEActualBandData

end
end ComponentBandBridge
end SquareIce
