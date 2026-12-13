import SquareIce.RaySpinka.Finite.EvenDomainPadding
import SquareIce.RaySpinka.Geometry.MaximalEvenDomain
import SquareIce.TorusLimit.ZeroWindingTwoGauge

set_option autoImplicit false
set_option warningAsError true

/-!
# Replacing a torus height inside a constant even boundary

For a sufficiently large torus we change the height only on the residues
of the strict interior. We normalise the height at the origin and choose
the gauge preserving the spin at a fixed boundary vertex.
-/

open Filter SquareIce InfiniteVolume TorusLimit
namespace SquareIce.RaySpinka.FiniteHeight

open MaximalEvenDomain EvenDomainPadding

/-- Every finite set of vertices embeds in all sufficiently large even tori. -/
theorem eventually_vertexMod_injOn (D : Finset Lattice) :
    ∀ᶠ k : ℕ in atTop, Set.InjOn (vertexMod (2 * (k + 1))) (↑D : Set Lattice) := by
  apply D.eventually_all.mpr
  intro x _
  apply D.eventually_all.mpr
  intro y _
  filter_upwards [torusL1Distance_vertexMod_eventually x y] with k h he
  rw [he] at h
  have hz : l1Distance x y = 0 := by
    simpa [torusL1Distance, cyclicDistance] using h.symm
  apply Prod.ext <;> simp only [l1Distance] at hz <;> omega

variable {L : ℕ} [NeZero L]

private theorem normalise (p : Environment.Torus.Vertex L → ℤ)
    (hp : OneLipschitz (fun x => p (vertexMod L x))) (a : Lattice)
    (s : ZeroWindingEnvironment L × Bool) :
    ∃ t : ZeroWindingEnvironment L × Bool,
      (∀ x, twoGaugeHeight t x - twoGaugeHeight t a = p (vertexMod L x) - p (vertexMod L a)) ∧
      evenSpin (twoGaugeHeight t) a = evenSpin (twoGaugeHeight s) a := by
  let f : Lattice → ℤ := fun x => p (vertexMod L x) - p (vertexMod L 0)
  have h : OneLipschitz f := by
    intro x y e
    simpa only [f, sub_sub_sub_cancel_right] using hp x y e
  let H : TorusHeight L := ⟨⟨f, sub_self _, h⟩, fun x => by
    change f (x + ((L : ℤ), 0)) = f x ∧ f (x + (0, (L : ℤ))) = f x
    simp [f, vertexMod]⟩
  let ω := zeroWindingEnvironmentOfHeight L H
  have ht : zeroWindingHeight ω = H := zeroWindingHeight_environmentOfHeight L H
  have hb : ∃ b : Bool, evenSpin (twoGaugeHeight (ω, b)) a = evenSpin (twoGaugeHeight s) a := by
    by_cases he : evenSpin (zeroWindingHeight ω).1.1 a = evenSpin (twoGaugeHeight s) a
    · exact ⟨false, (evenSpin_twoGaugeHeight (ω, false) a).trans he⟩
    refine ⟨true, (evenSpin_twoGaugeHeight (ω, true) a).trans ?_⟩
    change -evenSpin (zeroWindingHeight ω).1.1 a = _
    have h₁ := evenSpin_eq_or (zeroWindingHeight ω).1.1 a
    have h₂ := evenSpin_eq_or (twoGaugeHeight s) a
    omega
  obtain ⟨b, hb⟩ := hb
  refine ⟨(ω, b), fun x => ?_, hb⟩
  change (zeroWindingHeight ω).1.1 x + twoGaugeOffset b -
    ((zeroWindingHeight ω).1.1 a + twoGaugeOffset b) = _
  rw [add_sub_add_right_eq_sub, ht]
  exact sub_sub_sub_cancel_right _ _ _

/-- In a finite region with constant boundary height we insert any height
with zero boundary values. The exterior heights relative to the chosen
boundary vertex and its spin stay fixed, even if the region contains zero. -/
theorem exists_torus_patch {D : Finset Lattice}
    (hinj : Set.InjOn (vertexMod L) (↑D : Set Lattice))
    (he : EvenBoundary D) {a : Lattice} (ha : a ∈ bd D)
    (s : ZeroWindingEnvironment L × Bool)
    (hs : ∀ v ∈ bd D, twoGaugeHeight s v = twoGaugeHeight s a)
    (y : Height01 D) :
    ∃ t : ZeroWindingEnvironment L × Bool,
      (∀ v ∈ D, twoGaugeHeight t v - twoGaugeHeight t a = extendHeight D y v) ∧
      (∀ w, (∀ u ∈ D, vertexMod L w ≠ vertexMod L u) →
        twoGaugeHeight t w - twoGaugeHeight t a = twoGaugeHeight s w - twoGaugeHeight s a) ∧
      evenSpin (twoGaugeHeight t) a = evenSpin (twoGaugeHeight s) a := by
  let f : D → Environment.Torus.Vertex L := fun x => vertexMod L x.1
  have hf : Function.Injective f := fun x y e => Subtype.ext (hinj x.2 y.2 e)
  let g : D → ℤ := fun x => extendHeight D y x.1 + twoGaugeHeight s a
  let r := fun v => twoGaugeHeight s (vertexRep L v)
  let p := Function.extend f g r
  have hi (v) (hv : v ∈ D) :
      p (vertexMod L v) = extendHeight D y v + twoGaugeHeight s a :=
    hf.extend_apply g r ⟨v, hv⟩
  have hm {x z : Lattice} (e : vertexMod L x = vertexMod L z) :
      twoGaugeHeight s x = twoGaugeHeight s z :=
    congrArg (· + twoGaugeOffset s.2)
      (torusHeight_apply_of_vertexMod_eq L (h := zeroWindingHeight s.1) e)
  have ho (w) (hw : ∀ u ∈ D, vertexMod L w ≠ vertexMod L u) :
      p (vertexMod L w) = twoGaugeHeight s w := by
    refine (Function.extend_apply' (f := f) g r _ ?_).trans (hm (vertexMod_vertexRep L _))
    rintro ⟨u, hu⟩
    exact hw u.1 u.2 hu.symm
  have hb (v) (hv : v ∈ bd D) : p (vertexMod L v) = twoGaugeHeight s v := by
    rw [hi v (bd_subset D hv), hs v hv]
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    rw [extendHeight, dif_pos u.2, height_boundary_zero he y u hu, zero_add]
  have edge (x z : Lattice) (hx : p (vertexMod L x) ≠ twoGaugeHeight s x) (e : Adjacent x z) :
      |p (vertexMod L x) - p (vertexMod L z)| = 1 := by
    obtain ⟨v, hv, h⟩ : ∃ v ∈ D, vertexMod L x = vertexMod L v := by
      by_contra! hn
      exact hx (ho x hn)
    have hn : v ∉ bd D := fun h' => hx ((congrArg p h).trans ((hb v h').trans (hm h).symm))
    let w := z + (v - x)
    have had : ColoringAdjacent v w := by
      apply (coloringAdjacent_iff_adjacent _ _).mpr
      simpa only [add_sub_cancel] using ComponentTranslation.adjacent_add (v - x) e
    have hw : w ∈ D := by
      by_contra h'
      exact hn (mem_bd_iff.mpr ⟨hv, w, h', had⟩)
    have h' : vertexMod L w = vertexMod L z := by
      rw [show w = z + (v - x) from rfl, vertexMod_add, vertexMod_sub, h, sub_self, add_zero]
    rw [h, ← h', hi v hv, hi w hw, add_sub_add_right_eq_sub]
    exact (isHeight_iff_adjacent _).mp (extendHeight_isHeight D y) v w had
  have hp : OneLipschitz (fun x => p (vertexMod L x)) := by
    intro x z e
    change |p (vertexMod L x) - p (vertexMod L z)| = 1
    by_cases hx : p (vertexMod L x) = twoGaugeHeight s x
    · by_cases hz : p (vertexMod L z) = twoGaugeHeight s z
      · rw [hx, hz]
        exact oneLipschitz_twoGaugeHeight s x z e
      · rw [abs_sub_comm]
        exact edge z x hz (adjacent_symm e)
    · exact edge x z hx e
  obtain ⟨t, ht, hspin⟩ := normalise p hp a s
  refine ⟨t, fun v hv => ?_, fun w hw => ?_, hspin⟩
  · rw [ht, hi v hv, hb a ha, add_sub_cancel_right]
  · rw [ht, ho w hw, hb a ha]

end SquareIce.RaySpinka.FiniteHeight
