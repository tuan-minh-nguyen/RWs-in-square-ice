import SquareIce.TorusLimit.DKKLMHighHeightCircuitTransport
import SquareIce.Analysis.ReversibleHeightSource

set_option warningAsError true

/-!
# Absolute-level obstructions for the DKKLM intermediate circuit family

A signed agreement circuit surrounding a seed has a vertex on the seed's
horizontal line.  This is extracted directly from a nonzero winding summand;
the unit diagonal geometry makes the corresponding winding edge have an
endpoint at that height.  Consequently an exact-level circuit cannot be put
in an arbitrarily small native annulus.  In particular, the level-98 member
of the literal 44-level family forces a scale bound involving its value at
the seed.  No counting or probability estimate is asserted.
-/

open scoped BigOperators ENNReal
open SquareIce Environment.Torus
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.PartialCircuitBlocking

namespace SquareIce.DKKLMIntermediateLevelGeometry

open InfiniteVolume
open SquareIce.TorusLimit.DKKLMAuxiliary

private lemma endpoint_eq_of_unit_step_span {a b s : ℤ}
    (hstep : b = a + 1 ∨ b = a - 1)
    (hspan : (a ≤ s ∧ s < b) ∨ (b ≤ s ∧ s < a)) : a = s ∨ b = s := by
  omega

/-- A surrounding signed agreement circuit meets the horizontal line through
its seed at one of the original list vertices. -/
theorem exists_mem_snd_eq_of_mem_boundedComplementInterior
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {seed : Lattice}
    (hs : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    ∃ z ∈ γ, z.2 = seed.2 := by
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have hlen := C.2.2.2
    omega⟩
  let P := agreementCircuitPolygon C
  have hw : P.winding (Pick.toReal seed) ≠ 0 :=
    ((mem_boundedComplementInterior_iff_winding P
      (agreementCircuitPolygon_isSimple C) _).mp hs).2
  rw [Pick.LatticePolygon.winding] at hw
  have hex : ∃ i, Pick.LatticePolygon.edgeWind (Pick.toReal (P.vert i))
      (Pick.toReal (P.vert (i + 1))) (Pick.toReal seed) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hw (Finset.sum_eq_zero fun i _ => hn i)
  obtain ⟨i, hi⟩ := hex
  have hspan := Pick.edgeWind_ne_zero_imp_span _ _ _ _ hi
  change ((((P.vert i).2 : ℝ) ≤ (seed.2 : ℝ) ∧
      (seed.2 : ℝ) < ((P.vert (i + 1)).2 : ℝ)) ∨
    (((P.vert (i + 1)).2 : ℝ) ≤ (seed.2 : ℝ) ∧
      (seed.2 : ℝ) < ((P.vert i).2 : ℝ))) at hspan
  have hspanInt :
      ((P.vert i).2 ≤ seed.2 ∧ seed.2 < (P.vert (i + 1)).2) ∨
        ((P.vert (i + 1)).2 ≤ seed.2 ∧ seed.2 < (P.vert i).2) := by
    exact_mod_cast hspan
  have hdiag := (agreementCircuitPolygon_cyclic_agreement C i).1
  change DiagonalAdjacent (P.vert i) (P.vert (i + 1)) at hdiag
  rw [diagonalAdjacent_iff_coords] at hdiag
  have hstep : (P.vert (i + 1)).2 = (P.vert i).2 + 1 ∨
      (P.vert (i + 1)).2 = (P.vert i).2 - 1 := by
    rcases hdiag with hdiag | hdiag | hdiag | hdiag
    · exact Or.inl hdiag.2
    · exact Or.inr hdiag.2
    · exact Or.inr hdiag.2
    · exact Or.inl hdiag.2
  have hendpoint : (P.vert i).2 = seed.2 ∨ (P.vert (i + 1)).2 = seed.2 :=
    endpoint_eq_of_unit_step_span hstep hspanInt
  rcases hendpoint with heq | heq
  · exact ⟨P.vert i, agreementCircuitPolygon_vert_mem' C i, heq⟩
  · exact ⟨P.vert (i + 1), agreementCircuitPolygon_vert_mem' C (i + 1), heq⟩

/-- Membership in the native centred face box bounds the native `l∞` radius. -/
theorem latticeRadius_le_of_mem_centeredFaceBox_native {seed z : Lattice} {R : ℕ}
    (hz : z ∈ centeredFaceBox seed R) : latticeRadius seed z ≤ R := by
  rw [mem_centeredFaceBox] at hz
  simp only [latticeRadius]
  omega

/-- An exact-level surrounding circuit has a horizontal-axis witness whose
height displacement is bounded by its native annulus radius. -/
theorem exists_axis_heightDisplacement_le_latticeRadius
    {h : Lattice → ℤ} (hh : OneLipschitz h) {k : ℤ} {γ : List Lattice}
    (C : ExactLevelAgreementCircuit h k γ) {seed : Lattice}
    (hs : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C.1)) :
    ∃ z ∈ γ, z.2 = seed.2 ∧
      |k - h seed| ≤ (latticeRadius seed z : ℤ) := by
  obtain ⟨z, hz, hy⟩ := exists_mem_snd_eq_of_mem_boundedComplementInterior C.1 hs
  refine ⟨z, hz, hy, ?_⟩
  have hd := InfiniteVolume.StationaryModel.ReversibleHeight.abs_height_sub_le_l1Distance
    hh z seed
  rw [C.2 z hz] at hd
  simpa only [TorusLimit.l1Distance, latticeRadius, hy, sub_self, Int.natAbs_zero,
    add_zero, max_eq_left (Nat.zero_le _), Int.natCast_natAbs] using hd

/-- The same displacement bound with the ambient outer-box radius. -/
theorem exists_axis_heightDisplacement_le_outerRadius
    {h : Lattice → ℤ} (hh : OneLipschitz h) {seed : Lattice} {k : ℤ} {γ : List Lattice}
    (C : ExactLevelAgreementCircuit h k γ)
    (hs : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C.1))
    {R : ℕ} (hR : ∀ z ∈ γ, z ∈ centeredFaceBox seed R) :
    |k - h seed| ≤ (R : ℤ) := by
  obtain ⟨z, hz, _hy, hd⟩ := exists_axis_heightDisplacement_le_latticeRadius hh C hs
  have hr := latticeRadius_le_of_mem_centeredFaceBox_native (hR z hz)
  exact hd.trans (by exact_mod_cast hr)

/-- Every member of the literal intermediate family at index `i` gives the
outer-radius lower bound `|12+2i-h(seed)| ≤ R`. -/
theorem abs_intermediateLevel_sub_height_seed_le_outerRadius
    {h : Lattice → ℤ} (hh : OneLipschitz h) {seed : Lattice} {r R : ℕ}
    (F : IntermediateLevelCircuitFamily h seed r R) (i : Fin 44) :
    |dkklmIntermediateLevel i - h seed| ≤ (R : ℤ) := by
  apply exists_axis_heightDisplacement_le_outerRadius hh (F.exactLevel i) (F.surrounds i)
  intro z hz
  exact (List.forall_iff_forall_mem.mp (F.annulus i) z hz).1

/-- In the origin-normalized gauge, the level-98 circuit requires outer radius
at least 98. -/
theorem ninetyEight_le_outerRadius_of_height_seed_zero
    {h : Lattice → ℤ} (hh : OneLipschitz h) {seed : Lattice} {r R : ℕ}
    (F : IntermediateLevelCircuitFamily h seed r R) (hseed : h seed = 0) :
    98 ≤ R := by
  let i : Fin 44 := ⟨43, by omega⟩
  have hd := abs_intermediateLevel_sub_height_seed_le_outerRadius hh F i
  have hlevel : dkklmIntermediateLevel i = 98 := by
    simp [dkklmIntermediateLevel, i]
  rw [hlevel, hseed] at hd
  norm_num at hd
  exact_mod_cast hd

end SquareIce.DKKLMIntermediateLevelGeometry

namespace SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport

open SquareIce.DKKLMIntermediateLevelGeometry
open SquareIce.TorusLimit.DKKLMAuxiliary.PlanarCircuitTransport
open InfiniteVolume

variable {L : ℕ} [NeZero L]

/-- Every planar completion has exactly the exterior two-gauge value at the
origin. -/
theorem planarHeightFibre_apply_origin (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a) :
    f.1 0 = twoGaugeHeight a 0 := by
  exact f.2.2 0 (fun hx => D.origin_outside hx.1)

/-- A uniform level-98 displacement larger than the outer radius makes the
literal intermediate-family event empty. -/
theorem intermediateLevelFamilyEvent_eq_empty_of_small_outerRadius
    {D : PolarDomain L} (a : ZeroWindingEnvironment L × Bool)
    (seed : Lattice) (r R : ℕ)
    (hsmall : ∀ f : PlanarHeightFibre D a, (R : ℤ) < |98 - f.1 seed|) :
    intermediateLevelFamilyEvent (D := D) a seed r R = ∅ := by
  ext f
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨F, _hcanonical⟩
  let i : Fin 44 := ⟨43, by omega⟩
  have hd := abs_intermediateLevel_sub_height_seed_le_outerRadius f.2.1 F i
  have hlevel : dkklmIntermediateLevel i = 98 := by
    simp [dkklmIntermediateLevel, i]
  rw [hlevel] at hd
  exact (not_le_of_gt (hsmall f)) hd

/-- The corresponding literal count vanishes. -/
theorem natCard_intermediateLevelFamilyEvent_eq_zero_of_small_outerRadius
    {D : PolarDomain L} (a : ZeroWindingEnvironment L × Bool)
    (seed : Lattice) (r R : ℕ)
    (hsmall : ∀ f : PlanarHeightFibre D a, (R : ℤ) < |98 - f.1 seed|) :
    Nat.card (intermediateLevelFamilyEvent (D := D) a seed r R) = 0 := by
  rw [intermediateLevelFamilyEvent_eq_empty_of_small_outerRadius a seed r R hsmall]
  simp

/-- **Native scale obstruction to the normalized counting premise.**  On a
nonempty finite planar fibre, the premise
`δ * card fibre ≤ card intermediateFamily` forces `δ = 0` whenever every
fibre member violates the necessary level-98 outer-radius bound. -/
theorem delta_eq_zero_of_intermediateLevel_counting_small_outerRadius
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (seed : Lattice) (r R : ℕ)
    (hsmall : ∀ f : PlanarHeightFibre D a, (R : ℤ) < |98 - f.1 seed|)
    {δ : ℝ≥0∞}
    (hδ : δ * (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) ≤
      (Nat.card (intermediateLevelFamilyEvent (D := D) a seed r R) : ℝ≥0∞)) :
    δ = 0 := by
  let _ : Finite (PlanarHeightFibre D a) :=
    (planarHeightFibre_finite_and_nonempty hD a).1
  let _ : Nonempty (PlanarHeightFibre D a) :=
    (planarHeightFibre_finite_and_nonempty hD a).2
  have hN : 0 < Nat.card (PlanarHeightFibre D a) := Nat.card_pos
  have hN' : (0 : ℝ≥0∞) < (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) := by
    exact_mod_cast hN
  have hzero : δ * (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) = 0 := by
    apply le_zero_iff.mp
    calc
      δ * (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) ≤
          (Nat.card (intermediateLevelFamilyEvent (D := D) a seed r R) : ℝ≥0∞) := hδ
      _ = 0 := by
        rw [natCard_intermediateLevelFamilyEvent_eq_zero_of_small_outerRadius
          a seed r R hsmall]
        simp
  exact (mul_eq_zero.mp hzero).resolve_right hN'.ne'

/-- In the origin-centred false gauge, no positive-\delta 44-level count is
possible with `R < 98`. -/
theorem delta_eq_zero_origin_false_of_outerRadius_lt_ninetyEight
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (ω : ZeroWindingEnvironment L) (r R : ℕ) (hR : R < 98) {δ : ℝ≥0∞}
    (hδ : δ * (Nat.card (PlanarHeightFibre D (ω, false)) : ℝ≥0∞) ≤
      (Nat.card (intermediateLevelFamilyEvent (D := D) (ω, false) 0 r R) : ℝ≥0∞)) :
    δ = 0 := by
  apply delta_eq_zero_of_intermediateLevel_counting_small_outerRadius hD
    (ω, false) 0 r R _ hδ
  intro f
  rw [planarHeightFibre_apply_origin]
  simp only [twoGaugeHeight_zero, twoGaugeOffset_false, sub_zero]
  norm_num
  exact_mod_cast hR

/-- In the origin-centred true gauge, the exact two-unit shift lowers the
corresponding impossible-count threshold to `R < 96`. -/
theorem delta_eq_zero_origin_true_of_outerRadius_lt_ninetySix
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (ω : ZeroWindingEnvironment L) (r R : ℕ) (hR : R < 96) {δ : ℝ≥0∞}
    (hδ : δ * (Nat.card (PlanarHeightFibre D (ω, true)) : ℝ≥0∞) ≤
      (Nat.card (intermediateLevelFamilyEvent (D := D) (ω, true) 0 r R) : ℝ≥0∞)) :
    δ = 0 := by
  apply delta_eq_zero_of_intermediateLevel_counting_small_outerRadius hD
    (ω, true) 0 r R _ hδ
  intro f
  rw [planarHeightFibre_apply_origin]
  simp only [twoGaugeHeight_zero, twoGaugeOffset_true]
  norm_num
  exact_mod_cast hR

end SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport
