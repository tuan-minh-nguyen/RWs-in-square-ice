import SquareIce.RaySpinka.Finite.FlatBoundary
import SquareIce.RaySpinka.Finite.TorusPatch
import SquareIce.RaySpinka.Estimates.EssentialRestart

set_option autoImplicit false
set_option warningAsError true

/-!
# Uniform heights inside a positive spin boundary

On a torus of zero winding we subtract the common boundary height.
We exchange the interior with an independent height with zero boundary
values. The exterior height differences and one spin determine the old
configuration once we restore its interior. We then pass to the common
weak limit on events depending on finitely many spins.
-/

open Filter MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus InfiniteVolume TorusLimit
open TorusLimit.Entropy TorusLimit.M7 TorusLimit.CommonLimitConstruction
open TorusLimit.DKKLMAuxiliary TorusLimit.DKKLMAuxiliary.PlaneExterior
open TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

namespace SquareIce.RaySpinka.SelectedZero
open FiniteHeight EvenDomainPadding MaximalEvenDomain Coupling
open scoped Classical

variable {L : ℕ} [NeZero L] {k : ℕ} {a : Lattice}

private abbrev liftSpin (s : ZeroWindingEnvironment L × Bool) : PlaneSpinState :=
  (periodicLift s.1.1, s.2)

private theorem plane_probability [Nonempty (ZeroWindingEnvironment L)]
    (A : Set PlaneSpinState) (hA : MeasurableSet A) :
    (planeSpinLaw (⟨zeroWindingFiniteVolumeMeasure L, inferInstance⟩ : ProbabilityMeasure Environment) :
      Measure PlaneSpinState).real A =
    probability (PMF.uniformOfFintype (ZeroWindingEnvironment L × Bool)) (liftSpin ⁻¹' A) := by
  let f := fun s : ZeroWindingEnvironment L => periodicLift s.1
  have hf : Measurable f := measurable_zeroWindingLift L
  have hg : Measurable (liftSpin (L := L)) := hf.prodMap measurable_id
  rw [SecondLargeDomain.probability_eq_toMeasure_real _ (hg hA), Measure.real,
    Measure.real, ← Measure.map_apply hg hA, uniform_prod]
  change ((Measure.map f (zeroWindingMeasure L)).prod
    (PMF.uniformOfFintype Bool).toMeasure A).toReal = _
  rw [show liftSpin (L := L) = Prod.map f id from rfl,
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  rfl

private theorem eq_of_relative {s t : ZeroWindingEnvironment L × Bool}
    (hd : ∀ v, twoGaugeHeight s v - twoGaugeHeight s a =
      twoGaugeHeight t v - twoGaugeHeight t a)
    (hs : evenSpin (twoGaugeHeight s) a = evenSpin (twoGaugeHeight t) a) : s = t := by
  have hω : s.1 = t.1 := by
    apply (zeroWindingHeightEquiv L).injective
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change (zeroWindingHeight s.1).1.1 v = (zeroWindingHeight t.1).1.1 v
    have h := hd v
    have h₀ := hd 0
    rw [twoGaugeHeight_zero, twoGaugeHeight_zero] at h₀
    unfold twoGaugeHeight at h h₀
    omega
  apply Prod.ext hω
  rw [evenSpin_twoGaugeHeight, evenSpin_twoGaugeHeight, hω] at hs
  have h := evenSpin_eq_or (zeroWindingHeight t.1).1.1 a
  cases hs' : s.2 <;> cases ht' : t.2 <;> simp only [hs', ht', Bool.false_eq_true,
    if_false, if_true] at hs <;> first | rfl | omega

private theorem flat_of_patch (t : ZeroWindingEnvironment L × Bool)
    (hs : evenSpin (twoGaugeHeight t) a = 1) (y : Height01 (evenBox k))
    (hi : ∀ v ∈ evenBox k, twoGaugeHeight t v - twoGaugeHeight t a = extendHeight _ y v) :
    liftSpin t ∈ flatBoundary k := by
  have h (v) (hv : v ∈ bd (evenBox k)) : twoGaugeHeight t v = twoGaugeHeight t a := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    apply sub_eq_zero.mp
    rw [hi _ w.2, extendHeight, dif_pos w.2]
    exact height_boundary_zero (evenBox_boundary k) y w hw
  have spin (v) (hv : v ∈ bd (evenBox k)) : evenSpin (twoGaugeHeight t) v = 1 := by
    rw [evenSpin, h v hv]
    exact hs
  exact funext (fun v : bd (evenBox k) => decide_eq_true (spin v.1 v.2))

private theorem replace_flat (hk : 2 ≤ k) (ha : a ∈ bd (evenBox k))
    (hinj : Set.InjOn (vertexMod L) (↑(evenBox k) : Set Lattice))
    (s : ZeroWindingEnvironment L × Bool) (hs : liftSpin s ∈ flatBoundary k)
    (y : Height01 (evenBox k)) :
    ∃ t : ZeroWindingEnvironment L × Bool, liftSpin t ∈ flatBoundary k ∧
      (∀ v ∈ evenBox k, twoGaugeHeight t v - twoGaugeHeight t a = extendHeight _ y v) ∧
      ∀ w, (∀ u ∈ evenBox k, vertexMod L w ≠ vertexMod L u) →
        twoGaugeHeight t w - twoGaugeHeight t a = twoGaugeHeight s w - twoGaugeHeight s a := by
  obtain ⟨t, hi, ho, hspin⟩ := exists_torus_patch hinj (evenBox_boundary k) ha s
    (fun _ hv => flatBoundary_height hk hs hv ha) y
  refine ⟨t, ?_, hi, ho⟩
  have hb := flatBoundary_spin hs ha
  rw [show planeHeight (liftSpin s) = twoGaugeHeight s from rfl] at hb
  exact flat_of_patch (a := a) t (hspin.trans hb) y hi

private theorem restrict_flat (hk : 2 ≤ k) (ha : a ∈ bd (evenBox k))
    (s : ZeroWindingEnvironment L × Bool) (hs : liftSpin s ∈ flatBoundary k) :
    ∃ x : Height01 (evenBox k),
      ∀ v ∈ evenBox k, twoGaugeHeight s v - twoGaugeHeight s a = extendHeight _ x v := by
  let f (v : evenBox k) := twoGaugeHeight s v.1 - twoGaugeHeight s a
  have h₁ (v w : evenBox k) (e : ColoringAdjacent v.1 w.1) : |f v - f w| = 1 := by
    rw [show f v - f w = twoGaugeHeight s v.1 - twoGaugeHeight s w.1 from
      sub_sub_sub_cancel_right _ _ _]
    exact oneLipschitz_twoGaugeHeight s _ _ ((coloringAdjacent_iff_adjacent _ _).mp e)
  have h₂ (v : evenBox k) (hv : v ∈ internalBoundary (evenBox k)) : f v = height01 v.1 := by
    have h : twoGaugeHeight s v.1 = twoGaugeHeight s a :=
      flatBoundary_height hk hs (Finset.mem_image.mpr ⟨v, hv, rfl⟩) ha
    simp only [f, h, sub_self, height01, if_pos (evenBox_boundary _ v hv)]
  refine ⟨⟨f, h₁, h₂⟩, fun v hv => ?_⟩
  simp only [extendHeight, dif_pos hv, f]

private theorem eq_of_inside_outside {s t : ZeroWindingEnvironment L × Bool}
    (ha : a ∈ bd (evenBox k)) (hs : liftSpin s ∈ flatBoundary k) (ht : liftSpin t ∈ flatBoundary k)
    (hi : ∀ v ∈ evenBox k, twoGaugeHeight s v - twoGaugeHeight s a =
      twoGaugeHeight t v - twoGaugeHeight t a)
    (ho : ∀ w, (∀ u ∈ evenBox k, vertexMod L w ≠ vertexMod L u) →
      twoGaugeHeight s w - twoGaugeHeight s a = twoGaugeHeight t w - twoGaugeHeight t a) :
    s = t := by
  have hh := (flatBoundary_spin hs ha).trans (flatBoundary_spin ht ha).symm
  rw [show planeHeight (liftSpin s) = twoGaugeHeight s from rfl,
    show planeHeight (liftSpin t) = twoGaugeHeight t from rfl] at hh
  apply eq_of_relative (a := a) _ hh
  intro v
  by_cases h : ∀ u ∈ evenBox k, vertexMod L v ≠ vertexMod L u
  · exact ho v h
  push Not at h
  obtain ⟨u, hu, e⟩ := h
  have he (x : ZeroWindingEnvironment L × Bool) : twoGaugeHeight x v = twoGaugeHeight x u :=
    congrArg (· + twoGaugeOffset x.2) (torusHeight_apply_of_vertexMod_eq L
      (h := zeroWindingHeight x.1) e)
  rw [he s, he t]
  exact hi u hu

variable [Fintype (Height01 (evenBox k))] [Nonempty (Height01 (evenBox k))]

private theorem exchange_flat [Nonempty (ZeroWindingEnvironment L)] (hk : 2 ≤ k)
    (ha : a ∈ bd (evenBox k)) (hinj : Set.InjOn (vertexMod L) (↑(evenBox k) : Set Lattice))
    (A : Set PlaneSpinState) (C : Set (Height01 (evenBox k)))
    (hC : ∀ s ∈ flatBoundary k ∩ A, ∀ x : Height01 (evenBox k),
      (∀ v ∈ evenBox k, planeHeight s v - planeHeight s a = extendHeight _ x v) → x ∈ C) :
    let p := PMF.uniformOfFintype (ZeroWindingEnvironment L × Bool)
    probability p (liftSpin ⁻¹' (flatBoundary k ∩ A)) ≤
      probability (PMF.uniformOfFintype (Height01 (evenBox k))) C *
        probability p (liftSpin ⁻¹' flatBoundary k) := by
  let X := ZeroWindingEnvironment L × Bool
  let Y := Height01 (evenBox k)
  let S : Set X := liftSpin ⁻¹' (flatBoundary k ∩ A)
  let T : Set X := liftSpin ⁻¹' flatBoundary k
  choose inside hi using fun s : S => restrict_flat hk ha s.1 s.2.1
  choose put hp using fun s : S => replace_flat hk ha hinj s.1 s.2.1
  have hc (s : S) : inside s ∈ C := hC _ s.2 (inside s) (hi s)
  let f : S × Y → T × C := fun z =>
    (⟨put z.1 z.2, (hp z.1 z.2).1⟩, ⟨inside z.1, hc z.1⟩)
  apply probability_swap_le f
  rintro ⟨s, y⟩ ⟨t, w⟩ e
  have hout : put s y = put t w := congrArg (fun z : T × C => z.1.1) e
  have hin : inside s = inside t := congrArg (fun z : T × C => z.2.1) e
  apply Prod.ext
  · apply Subtype.ext
    refine eq_of_inside_outside ha s.2.1 t.2.1 ?_ ?_
    · intro v hv
      rw [hi s v hv, hi t v hv, hin]
    · intro v hv
      rw [← (hp s y).2.2 v hv, ← (hp t w).2.2 v hv, hout]
  · apply Subtype.ext
    funext v
    have hy := (hp s y).2.1 v.1 v.2
    have hw := (hp t w).2.1 v.1 v.2
    rw [hout] at hy
    simpa only [extendHeight, dif_pos v.2] using hy.symm.trans hw

/-- For a finite observation on the plane, we bound its mass on the
positive boundary event by counting its possible centred interiors.
We pass to the limit before dividing by the boundary probability. -/
theorem flat_inter_le (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hk : 2 ≤ k) (ha : a ∈ bd (evenBox k))
    (A : Set PlaneSpinState) (hA : IsClopen A) (C : Set (Height01 (evenBox k)))
    (hC : ∀ s ∈ flatBoundary k ∩ A, ∀ x : Height01 (evenBox k),
      (∀ v ∈ evenBox k, planeHeight s v - planeHeight s a = extendHeight _ x v) → x ∈ C) :
    let μ := (planeSpinLaw H.law : Measure PlaneSpinState)
    μ.real (flatBoundary k ∩ A) ≤
      probability (PMF.uniformOfFintype (Height01 (evenBox k))) C * μ.real (flatBoundary k) := by
  have h := tendsto_zeroWindingPlaneSequence H U
  have hb : IsClopen (flatBoundary k) := isClopen_planePatternCell _ _
  refine le_of_tendsto_of_tendsto (LimitCoupling.tendsto_measureReal_of_isClopen h (hb.inter hA))
    ((LimitCoupling.tendsto_measureReal_of_isClopen h hb).const_mul _) ?_
  filter_upwards [FiniteHeight.eventually_vertexMod_injOn (evenBox k)] with n hinj
  rw [zeroWindingPlaneSequence_eq_planeSpinLaw, zeroWindingProbability,
    plane_probability _ (hb.inter hA).1.measurableSet, plane_probability _ hb.1.measurableSet]
  exact exchange_flat hk ha hinj A C hC

end SquareIce.RaySpinka.SelectedZero
