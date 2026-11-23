import SquareIce.Components.DualFill

/-!
# Translation of actual agreement components

For an even lattice translation, the re-anchored height has a common spin
gauge. This file transports open steps, complement components, finite-support
potentials, exterior geometries, fills, and radii with that gauge made
explicit. Potential transport uses finite-support uniqueness, so the two
canonical exterior anchors are never identified. The signed odd-spin times
potential summand is gauge invariant. No fixed-family band sum or global
realization is asserted: those need an explicit reindexing of shifted seeds.
-/

open Classical

namespace SquareIce
namespace ComponentTranslation

/-- Translate a height and renormalize it to vanish at the origin. -/
def translatedHeight (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) : ℤ × ℤ → ℤ :=
  fun x => h (x + z) - h z

@[simp] lemma translatedHeight_zero (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) :
    translatedHeight h z 0 = 0 := by simp [translatedHeight]

lemma adjacent_add (z : ℤ × ℤ) {x y : ℤ × ℤ} (hxy : Adjacent x y) :
    Adjacent (x + z) (y + z) := by
  rcases hxy with h | h | h | h
  · exact Or.inl (by rw [h]; abel)
  · exact Or.inr (Or.inl (by rw [h]; abel))
  · exact Or.inr (Or.inr (Or.inl (by rw [h]; abel)))
  · exact Or.inr (Or.inr (Or.inr (by rw [h]; abel)))

lemma translatedHeight_oneLipschitz {h : ℤ × ℤ → ℤ}
    (hh : OneLipschitz h) (z : ℤ × ℤ) : OneLipschitz (translatedHeight h z) := by
  intro x y hxy
  have hlip := hh (x + z) (y + z) (adjacent_add z hxy)
  simp only [translatedHeight]
  rw [show h (x + z) - h z - (h (y + z) - h z) = h (x + z) - h (y + z) by ring]
  exact hlip

lemma evenFace_add_iff {x z : ℤ × ℤ} (hz : EvenFace z) :
    EvenFace (x + z) ↔ EvenFace x := by
  unfold EvenFace at hz ⊢
  obtain ⟨k, hk⟩ := hz
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l - k, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add] at hl
    omega
  · rintro ⟨l, hl⟩
    refine ⟨l + k, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add]
    omega

lemma oddFace_add_iff {x z : ℤ × ℤ} (hz : EvenFace z) :
    OddFace (x + z) ↔ OddFace x := by
  unfold EvenFace at hz
  unfold OddFace
  obtain ⟨k, hk⟩ := hz
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l - k, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add] at hl
    omega
  · rintro ⟨l, hl⟩
    refine ⟨l + k, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add]
    omega

lemma diagonalAdjacent_add (z : ℤ × ℤ) {x y : ℤ × ℤ}
    (hxy : DiagonalAdjacent x y) : DiagonalAdjacent (x + z) (y + z) := by
  rcases hxy with h | h | h | h
  · exact Or.inl (by rw [h]; abel)
  · exact Or.inr (Or.inl (by rw [h]; abel))
  · exact Or.inr (Or.inr (Or.inl (by rw [h]; abel)))
  · exact Or.inr (Or.inr (Or.inr (by rw [h]; abel)))

/-- `signPow` is multiplicative under subtraction of exponents. -/
lemma signPow_sub (a b : ℤ) : signPow (a - b) = signPow a * signPow b := by
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · have hab : Even (a - b) := by
      obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
      exact ⟨k - l, by omega⟩
    rw [signPow_of_even hab, signPow_of_even ha, signPow_of_even hb]
    norm_num
  · have hab : Odd (a - b) := by
      obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
      exact ⟨k - l - 1, by omega⟩
    rw [signPow_of_odd hab, signPow_of_even ha, signPow_of_odd hb]
    norm_num
  · have hab : Odd (a - b) := by
      obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
      exact ⟨k - l, by omega⟩
    rw [signPow_of_odd hab, signPow_of_odd ha, signPow_of_even hb]
    norm_num
  · have hab : Even (a - b) := by
      obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
      exact ⟨k - l, by omega⟩
    rw [signPow_of_even hab, signPow_of_odd ha, signPow_of_odd hb]
    norm_num

/-- The selected spin after an even translation is the shifted selected spin
multiplied by the gauge at the new origin. -/
lemma evenSpin_translatedHeight {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z)
    {u : ℤ × ℤ} (hu : EvenFace u) :
    evenSpin (translatedHeight h z) u =
      evenSpin h z * evenSpin h (u + z) := by
  have hze : Even (h z) := even_height h0 hh hz
  have hue : Even (h (u + z)) := even_height h0 hh ((evenFace_add_iff hz).2 hu)
  have hq : (translatedHeight h z u) / 2 = h (u + z) / 2 - h z / 2 := by
    obtain ⟨k, hk⟩ := hze; obtain ⟨l, hl⟩ := hue
    simp only [translatedHeight]
    omega
  rw [evenSpin, hq, signPow_sub, evenSpin, evenSpin]
  ring

/-- The opposite spin has exactly the same gauge as the selected spin. -/
lemma oddSpin_translatedHeight {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z)
    {v : ℤ × ℤ} (hv : OddFace v) :
    oddSpin (translatedHeight h z) v =
      evenSpin h z * oddSpin h (v + z) := by
  have hze : Even (h z) := even_height h0 hh hz
  have hvo : Odd (h (v + z)) := odd_height h0 hh ((oddFace_add_iff hz).2 hv)
  have hq : (translatedHeight h z v - 1) / 2 =
      (h (v + z) - 1) / 2 - h z / 2 := by
    obtain ⟨k, hk⟩ := hze; obtain ⟨l, hl⟩ := hvo
    simp only [translatedHeight]
    omega
  rw [oddSpin, hq, signPow_sub, oddSpin, evenSpin]
  ring

/-- Open complementary-component steps transport under even translations. -/
lemma oddOpenStep_translatedHeight_iff {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z) {v w : ℤ × ℤ} :
    OddOpenStep (translatedHeight h z) v w ↔
      OddOpenStep h (v + z) (w + z) := by
  constructor
  · rintro ⟨hd, hv, u, q, hu, hq, huv, huw, hqv, hqw, hs⟩
    refine ⟨diagonalAdjacent_add z hd, (oddFace_add_iff hz).2 hv,
      u + z, q + z, (evenFace_add_iff hz).2 hu, (evenFace_add_iff hz).2 hq,
      adjacent_add z huv, adjacent_add z huw, adjacent_add z hqv,
      adjacent_add z hqw, ?_⟩
    rw [evenSpin_translatedHeight h0 hh hz hu,
      evenSpin_translatedHeight h0 hh hz hq] at hs
    exact fun heq => hs (by rw [heq])
  · rintro ⟨hd, hv, u, q, hu, hq, huv, huw, hqv, hqw, hs⟩
    have hu0 : EvenFace (u - z) := (evenFace_add_iff (x := u - z) hz).1 (by simpa using hu)
    have hq0 : EvenFace (q - z) := (evenFace_add_iff (x := q - z) hz).1 (by simpa using hq)
    have hv0 : OddFace v := (oddFace_add_iff hz).1 hv
    refine ⟨?_, hv0, u - z, q - z, hu0, hq0, ?_, ?_, ?_, ?_, ?_⟩
    · have hd' := diagonalAdjacent_add (-z) hd
      simpa only [add_neg_cancel_right] using hd'
    · have h' := adjacent_add (-z) huv
      rw [show v + z + -z = v by abel] at h'
      simpa only [sub_eq_add_neg] using h'
    · have h' := adjacent_add (-z) huw
      rw [show w + z + -z = w by abel] at h'
      simpa only [sub_eq_add_neg] using h'
    · have h' := adjacent_add (-z) hqv
      rw [show v + z + -z = v by abel] at h'
      simpa only [sub_eq_add_neg] using h'
    · have h' := adjacent_add (-z) hqw
      rw [show w + z + -z = w by abel] at h'
      simpa only [sub_eq_add_neg] using h'
    · have heu := evenSpin_translatedHeight h0 hh hz hu0
      have heq := evenSpin_translatedHeight h0 hh hz hq0
      simp only [sub_add_cancel] at heu heq
      rw [heu, heq]
      exact fun heq' => hs (mul_left_cancel₀ (by
        rcases evenSpin_eq_or h z with h' | h' <;> rw [h'] <;> norm_num) heq')

/-- The actual component at a seed is the inverse translated image of the
actual component at the shifted seed. -/
lemma complementComponent_translatedHeight {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z) (seed : ℤ × ℤ) :
    complementComponent (translatedHeight h z) seed =
      (fun w => w + z) ⁻¹' complementComponent h (seed + z) := by
  ext w
  change Relation.EqvGen (OddOpenStep (translatedHeight h z)) seed w ↔
    Relation.EqvGen (OddOpenStep h) (seed + z) (w + z)
  constructor
  · intro hvw
    induction hvw with
    | rel x y hxy =>
        apply Relation.EqvGen.rel
        exact (oddOpenStep_translatedHeight_iff h0 hh hz).1 hxy
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y q _ _ ihxy iyq => exact Relation.EqvGen.trans _ _ _ ihxy iyq
  · intro hpath
    have aux : ∀ {x y : ℤ × ℤ}, Relation.EqvGen (OddOpenStep h) x y →
        Relation.EqvGen (OddOpenStep (translatedHeight h z)) (x - z) (y - z) := by
      intro x y hxy
      induction hxy with
      | rel a b hab =>
          apply Relation.EqvGen.rel
          apply (oddOpenStep_translatedHeight_iff h0 hh hz).2
          simpa only [sub_add_cancel] using hab
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y q _ _ ihxy iyq => exact Relation.EqvGen.trans _ _ _ ihxy iyq
    simpa only [add_sub_cancel_right] using aux hpath


lemma finite_complementComponent_translatedHeight {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z)
    (seed : ℤ × ℤ) (hC : (complementComponent h (seed + z)).Finite) :
    (complementComponent (translatedHeight h z) seed).Finite := by
  rw [complementComponent_translatedHeight h0 hh hz]
  exact hC.preimage (Equiv.addRight z).injective.injOn

/-- The component one-form transports with the common spin gauge. -/
lemma componentForm_translatedHeight {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z) (seed : ℤ × ℤ) :
    componentForm 1 (evenSpin (translatedHeight h z))
        (complementComponent (translatedHeight h z) seed) =
      fun u v => evenSpin h z *
        componentForm 1 (evenSpin h) (complementComponent h (seed + z))
          (u + z) (v + z) := by
  funext u v
  have hmem (w : ℤ × ℤ) :
      w ∈ complementComponent (translatedHeight h z) seed ↔
        w + z ∈ complementComponent h (seed + z) := by
    rw [complementComponent_translatedHeight h0 hh hz]
    rfl
  rcases evenFace_or_oddFace u with hu | hu
  · have hu' : EvenFace (u + z) := (evenFace_add_iff hz).2 hu
    by_cases hv : v ∈ complementComponent (translatedHeight h z) seed
    · have hv' : v + z ∈ complementComponent h (seed + z) := (hmem v).1 hv
      rw [componentForm_even_mem _ _ hu hv,
        componentForm_even_mem _ _ hu' hv',
        evenSpin_translatedHeight h0 hh hz hu]
      ring
    · have hv' : v + z ∉ complementComponent h (seed + z) := fun hc => hv ((hmem v).2 hc)
      rw [componentForm_even_not_mem _ _ hu hv,
        componentForm_even_not_mem _ _ hu' hv']
      simp
  · have hu0 : ¬ EvenFace u := not_evenFace_of_oddFace hu
    have hu' : ¬ EvenFace (u + z) := fun hc => hu0 ((evenFace_add_iff hz).1 hc)
    rcases evenFace_or_oddFace v with hv | hv
    · have hv' : EvenFace (v + z) := (evenFace_add_iff hz).2 hv
      by_cases huC : u ∈ complementComponent (translatedHeight h z) seed
      · have huC' : u + z ∈ complementComponent h (seed + z) := (hmem u).1 huC
        simp only [componentForm, hu0, hu', if_false, hv, hv', if_true,
          huC, huC', evenSpin_translatedHeight h0 hh hz hv]
        ring
      · have huC' : u + z ∉ complementComponent h (seed + z) := fun hc => huC ((hmem u).2 hc)
        simp [componentForm, hu0, hu', hv, hv', huC, huC']
    · have hv0 : ¬ EvenFace v := not_evenFace_of_oddFace hv
      have hv' : ¬ EvenFace (v + z) := fun hc => hv0 ((evenFace_add_iff hz).1 hc)
      simp [componentForm, hu0, hu', hv0, hv']

/-- The finite-support primitive transports with the same gauge as the spins.
No equality of the two independently chosen exterior anchors is assumed. -/
lemma componentPotential_translatedHeight {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z) (seed : ℤ × ℤ)
    (hC : (complementComponent h (seed + z)).Finite)
    (hC' : (complementComponent (translatedHeight h z) seed).Finite)
    (x : ℤ × ℤ) :
    componentPotential (translatedHeight h z) seed hC' x =
      evenSpin h z * componentPotential h (seed + z) hC (x + z) := by
  let χ : ℤ × ℤ → ℤ := fun y => evenSpin h z * componentPotential h (seed + z) hC (y + z)
  have hgrad : HasGradient χ (componentForm 1 (evenSpin (translatedHeight h z))
      (complementComponent (translatedHeight h z) seed)) := by
    intro u v huv
    have hg := componentPotential_gradient h (seed + z) hC (adjacent_add z huv)
    rw [componentForm_translatedHeight h0 hh hz]
    change evenSpin h z * componentPotential h (seed + z) hC (v + z) -
      evenSpin h z * componentPotential h (seed + z) hC (u + z) = _
    calc
      _ = evenSpin h z * (componentPotential h (seed + z) hC (v + z) -
          componentPotential h (seed + z) hC (u + z)) := by ring
      _ = _ := by rw [hg]
  have hfin : (Function.support χ).Finite := by
    apply Set.Finite.subset
      ((componentPotential_finite h (seed + z) hC).preimage
        (Equiv.addRight z).injective.injOn)
    intro y hy
    change componentPotential h (seed + z) hC (y + z) ≠ 0
    change evenSpin h z * componentPotential h (seed + z) hC (y + z) ≠ 0 at hy
    exact fun hy0 => hy (by rw [hy0, mul_zero])
  have heq := finiteSupported_primitive_unique
    (componentPotential_gradient (translatedHeight h z) seed hC') hgrad
    (componentPotential_finite (translatedHeight h z) seed hC') hfin
  exact congrFun heq x


lemma gauge_ne_zero (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) : evenSpin h z ≠ 0 := by
  rcases evenSpin_eq_or h z with hg | hg <;> rw [hg] <;> norm_num

lemma zeroStep_translatedHeight_iff {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z)
    (seed u v : ℤ × ℤ) :
    ZeroStep (componentForm 1 (evenSpin (translatedHeight h z))
        (complementComponent (translatedHeight h z) seed)) u v ↔
      ZeroStep (componentForm 1 (evenSpin h) (complementComponent h (seed + z)))
        (u + z) (v + z) := by
  have hform := congrFun (congrFun (componentForm_translatedHeight h0 hh hz seed) u) v
  constructor
  · rintro ⟨huv, hzero⟩
    refine ⟨adjacent_add z huv, ?_⟩
    have hm : evenSpin h z * componentForm 1 (evenSpin h)
        (complementComponent h (seed + z)) (u + z) (v + z) = 0 := by
      rw [← hform]
      exact hzero
    exact (mul_eq_zero.mp hm).resolve_left (gauge_ne_zero h z)
  · rintro ⟨huv, hzero⟩
    refine ⟨?_, ?_⟩
    · have huv' := adjacent_add (-z) huv
      simpa only [add_neg_cancel_right] using huv'
    · rw [hform, hzero, mul_zero]

lemma zeroConnected_translatedHeight_iff {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z)
    (seed u v : ℤ × ℤ) :
    ZeroConnected (componentForm 1 (evenSpin (translatedHeight h z))
        (complementComponent (translatedHeight h z) seed)) u v ↔
      ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h (seed + z)))
        (u + z) (v + z) := by
  constructor
  · intro hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail w q hwq hstep ih =>
        exact ih.tail ((zeroStep_translatedHeight_iff h0 hh hz seed _ _).1 hstep)
  · intro hpath
    have aux : ∀ {a b : ℤ × ℤ},
        ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h (seed + z))) a b →
        ZeroConnected (componentForm 1 (evenSpin (translatedHeight h z))
          (complementComponent (translatedHeight h z) seed)) (a - z) (b - z) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail w q hwq hstep ih =>
          apply ih.tail
          apply (zeroStep_translatedHeight_iff h0 hh hz seed _ _).2
          simpa only [sub_add_cancel] using hstep
    simpa only [add_sub_cancel_right] using aux hpath

/-- Any two anchors supplied with finite exterior geometries for one skew form
lie in the same zero-connected component: use a point outside both boxes. -/
lemma zeroConnected_exterior_anchors {a : FaceOneForm} (ha : EdgeSkew a)
    (G H : ExteriorGeometry a) : ZeroConnected a G.anchor H.anchor := by
  have hfin : (((G.excluded ∪ H.excluded : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Finite :=
    (G.excluded ∪ H.excluded).finite_toSet
  obtain ⟨p, hp⟩ := hfin.infinite_compl.nonempty
  have hpG : p ∉ G.excluded := by
    intro hc
    exact hp (by simp [hc])
  have hpH : p ∉ H.excluded := by
    intro hc
    exact hp (by simp [hc])
  exact (zeroConnected_symm ha (G.path p hpG)).trans (H.path p hpH)

/-- Translate the entire finite exterior certificate, not merely its anchor. -/
noncomputable def translatedExteriorGeometry {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z) (seed : ℤ × ℤ)
    (hC' : (complementComponent (translatedHeight h z) seed).Finite) :
    ExteriorGeometry (componentForm 1 (evenSpin h) (complementComponent h (seed + z))) where
  excluded := (exteriorGeometryOfFinite (s := 1)
    (sigma := evenSpin (translatedHeight h z)) hC').excluded.map (Equiv.addRight z).toEmbedding
  anchor := (exteriorGeometryOfFinite (s := 1)
    (sigma := evenSpin (translatedHeight h z)) hC').anchor + z
  path y hy := by
    have hx : (Equiv.addRight z).symm y ∉ (exteriorGeometryOfFinite (s := 1)
        (sigma := evenSpin (translatedHeight h z)) hC').excluded := by
      intro hc
      exact hy (Finset.mem_map_equiv.mpr hc)
    have hp := (exteriorGeometryOfFinite (s := 1)
      (sigma := evenSpin (translatedHeight h z)) hC').path _ hx
    have hp' := (zeroConnected_translatedHeight_iff h0 hh hz seed _ _).1 hp
    have hy' : (Equiv.addRight z).symm y + z = y := by
      exact (Equiv.addRight z).apply_symm_apply y
    rw [hy'] at hp'
    exact hp'

/-- Filled components are inverse images under the same translation. -/
lemma dualFill_translatedHeight {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z) (seed : ℤ × ℤ)
    (hC : (complementComponent h (seed + z)).Finite)
    (hC' : (complementComponent (translatedHeight h z) seed).Finite) :
    dualFill (translatedHeight h z) seed hC' =
      (fun x => x + z) ⁻¹' dualFill h (seed + z) hC := by
  let G := exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC
  let G' := exteriorGeometryOfFinite (s := 1)
    (sigma := evenSpin (translatedHeight h z)) hC'
  let Gs := translatedExteriorGeometry h0 hh hz seed hC'
  have ha : ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h (seed + z))) (G'.anchor + z) G.anchor := by
    exact zeroConnected_exterior_anchors
      (componentForm_skew 1 (evenSpin h) (complementComponent h (seed + z))) Gs G
  ext x
  change (¬ ZeroConnected (componentForm 1 (evenSpin (translatedHeight h z))
      (complementComponent (translatedHeight h z) seed)) x G'.anchor) ↔
    (¬ ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h (seed + z)))
      (x + z) G.anchor)
  rw [zeroConnected_translatedHeight_iff h0 hh hz]
  constructor
  · intro hn hp
    exact hn (hp.trans (zeroConnected_symm
      (componentForm_skew 1 (evenSpin h) (complementComponent h (seed + z))) ha))
  · intro hn hp
    exact hn (hp.trans ha)

/-- The actual dual fill transports by the inverse lattice translation. -/
lemma planeFill_translatedHeight {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z) (seed : ℤ × ℤ)
    (hC : (complementComponent h (seed + z)).Finite)
    (hC' : (complementComponent (translatedHeight h z) seed).Finite) :
    planeFill (translatedHeight h z) seed hC' =
      (fun p => p - Components.integerToPlane z) '' planeFill h (seed + z) hC := by
  have hF : dualFill (translatedHeight h z) seed hC' =
      (fun y => y - z) '' dualFill h (seed + z) hC := by
    rw [dualFill_translatedHeight h0 hh hz seed hC hC']
    ext x
    constructor
    · intro hx
      exact ⟨x + z, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      change y - z + z ∈ dualFill h (seed + z) hC
      simpa only [sub_add_cancel] using hy
  unfold planeFill
  rw [hF, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro y hy
  simp [Components.integerToPlane]

/-- Component radii are unchanged by even translation and re-anchoring. -/
lemma dualRadius_translatedHeight {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z) (seed : ℤ × ℤ)
    (hC : (complementComponent h (seed + z)).Finite)
    (hC' : (complementComponent (translatedHeight h z) seed).Finite) :
    dualRadius (translatedHeight h z) seed hC' = dualRadius h (seed + z) hC := by
  unfold dualRadius
  rw [planeFill_translatedHeight h0 hh hz seed hC hC']
  exact congrArg (1 + ·) ((IsometryEquiv.subRight (Components.integerToPlane z)).diam_image _)


/-- The signed component potential is gauge invariant. -/
lemma oddSpin_mul_componentPotential_translatedHeight {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z)
    {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h (seed + z)).Finite)
    (hC' : (complementComponent (translatedHeight h z) seed).Finite)
    (x : ℤ × ℤ) :
    oddSpin (translatedHeight h z) seed * componentPotential (translatedHeight h z) seed hC' x =
      oddSpin h (seed + z) * componentPotential h (seed + z) hC (x + z) := by
  rw [oddSpin_translatedHeight h0 hh hz hseed,
    componentPotential_translatedHeight h0 hh hz seed hC hC']
  have hg : evenSpin h z * evenSpin h z = 1 := signPow_sq _
  calc
    (evenSpin h z * oddSpin h (seed + z)) *
        (evenSpin h z * componentPotential h (seed + z) hC (x + z)) =
      (evenSpin h z * evenSpin h z) *
        (oddSpin h (seed + z) * componentPotential h (seed + z) hC (x + z)) := by ring
    _ = _ := by rw [hg, one_mul]

/-- One same-scale active-component predicate transports exactly. -/
lemma sameScale_predicate_translatedHeight {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : ℤ × ℤ} (hz : EvenFace z) (seed x : ℤ × ℤ)
    (hC : (complementComponent h (seed + z)).Finite)
    (hC' : (complementComponent (translatedHeight h z) seed).Finite) (t : ℝ) :
    (componentPotential (translatedHeight h z) seed hC' x ≠ 0 ∧
      t < dualRadius (translatedHeight h z) seed hC' ∧
      dualRadius (translatedHeight h z) seed hC' ≤ 2 * t) ↔
    (componentPotential h (seed + z) hC (x + z) ≠ 0 ∧
      t < dualRadius h (seed + z) hC ∧
      dualRadius h (seed + z) hC ≤ 2 * t) := by
  rw [componentPotential_translatedHeight h0 hh hz seed hC hC',
    dualRadius_translatedHeight h0 hh hz seed hC hC']
  constructor
  · rintro ⟨hn, hr⟩
    refine ⟨?_, hr⟩
    exact fun hx => hn (by rw [hx, mul_zero])
  · rintro ⟨hn, hr⟩
    exact ⟨mul_ne_zero (gauge_ne_zero h z) hn, hr⟩

lemma normalizedHeight_translate_as_translatedHeight (ω : Environment) (z : ℤ × ℤ) :
    normalizedHeight (translate z ω) = translatedHeight (normalizedHeight ω) z := by
  rw [normalizedHeight_translate]
  rfl

lemma evenSpin_normalizedHeight_translate (ω : Environment) {z : ℤ × ℤ}
    (hz : EvenFace z) {u : ℤ × ℤ} (hu : EvenFace u) :
    evenSpin (normalizedHeight (translate z ω)) u =
      evenSpin (normalizedHeight ω) z * evenSpin (normalizedHeight ω) (u + z) := by
  rw [normalizedHeight_translate_as_translatedHeight]
  exact evenSpin_translatedHeight (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hz hu

lemma oddSpin_normalizedHeight_translate (ω : Environment) {z : ℤ × ℤ}
    (hz : EvenFace z) {v : ℤ × ℤ} (hv : OddFace v) :
    oddSpin (normalizedHeight (translate z ω)) v =
      evenSpin (normalizedHeight ω) z * oddSpin (normalizedHeight ω) (v + z) := by
  rw [normalizedHeight_translate_as_translatedHeight]
  exact oddSpin_translatedHeight (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hz hv

lemma complementComponent_normalizedHeight_translate (ω : Environment) {z : ℤ × ℤ}
    (hz : EvenFace z) (seed : ℤ × ℤ) :
    complementComponent (normalizedHeight (translate z ω)) seed =
      (fun w => w + z) ⁻¹' complementComponent (normalizedHeight ω) (seed + z) := by
  rw [normalizedHeight_translate_as_translatedHeight]
  exact complementComponent_translatedHeight (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hz seed

lemma finite_complementComponent_normalizedHeight_translate (ω : Environment)
    {z : ℤ × ℤ} (hz : EvenFace z) (seed : ℤ × ℤ)
    (hC : (complementComponent (normalizedHeight ω) (seed + z)).Finite) :
    (complementComponent (normalizedHeight (translate z ω)) seed).Finite := by
  rw [normalizedHeight_translate_as_translatedHeight]
  exact finite_complementComponent_translatedHeight (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hz seed hC

lemma componentPotential_normalizedHeight_translate (ω : Environment) {z : ℤ × ℤ}
    (hz : EvenFace z) (seed : ℤ × ℤ)
    (hC : (complementComponent (normalizedHeight ω) (seed + z)).Finite)
    (hC' : (complementComponent (normalizedHeight (translate z ω)) seed).Finite)
    (x : ℤ × ℤ) :
    componentPotential (normalizedHeight (translate z ω)) seed hC' x =
      evenSpin (normalizedHeight ω) z *
        componentPotential (normalizedHeight ω) (seed + z) hC (x + z) := by
  have hCt : (complementComponent (translatedHeight (normalizedHeight ω) z) seed).Finite := by
    rw [← normalizedHeight_translate_as_translatedHeight]
    exact hC'
  simpa only [normalizedHeight_translate_as_translatedHeight] using
    (componentPotential_translatedHeight (normalizedHeight_zero ω)
      (normalizedHeight_oneLipschitz ω) hz seed hC hCt x)

lemma dualFill_normalizedHeight_translate (ω : Environment) {z : ℤ × ℤ}
    (hz : EvenFace z) (seed : ℤ × ℤ)
    (hC : (complementComponent (normalizedHeight ω) (seed + z)).Finite)
    (hC' : (complementComponent (normalizedHeight (translate z ω)) seed).Finite) :
    dualFill (normalizedHeight (translate z ω)) seed hC' =
      (fun x => x + z) ⁻¹' dualFill (normalizedHeight ω) (seed + z) hC := by
  generalize hgen : normalizedHeight (translate z ω) = ht at hC' ⊢
  have heq : ht = translatedHeight (normalizedHeight ω) z :=
    hgen.symm.trans (normalizedHeight_translate_as_translatedHeight ω z)
  cases heq
  exact dualFill_translatedHeight (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hz seed hC hC'

lemma dualRadius_normalizedHeight_translate (ω : Environment) {z : ℤ × ℤ}
    (hz : EvenFace z) (seed : ℤ × ℤ)
    (hC : (complementComponent (normalizedHeight ω) (seed + z)).Finite)
    (hC' : (complementComponent (normalizedHeight (translate z ω)) seed).Finite) :
    dualRadius (normalizedHeight (translate z ω)) seed hC' =
      dualRadius (normalizedHeight ω) (seed + z) hC := by
  have hCt : (complementComponent (translatedHeight (normalizedHeight ω) z) seed).Finite := by
    rw [← normalizedHeight_translate_as_translatedHeight]
    exact hC'
  simpa only [normalizedHeight_translate_as_translatedHeight] using
    (dualRadius_translatedHeight (normalizedHeight_zero ω)
      (normalizedHeight_oneLipschitz ω) hz seed hC hCt)

lemma planeFill_normalizedHeight_translate (ω : Environment) {z : ℤ × ℤ}
    (hz : EvenFace z) (seed : ℤ × ℤ)
    (hC : (complementComponent (normalizedHeight ω) (seed + z)).Finite)
    (hC' : (complementComponent (normalizedHeight (translate z ω)) seed).Finite) :
    planeFill (normalizedHeight (translate z ω)) seed hC' =
      (fun p => p - Components.integerToPlane z) ''
        planeFill (normalizedHeight ω) (seed + z) hC := by
  generalize hgen : normalizedHeight (translate z ω) = ht at hC' ⊢
  have heq : ht = translatedHeight (normalizedHeight ω) z :=
    hgen.symm.trans (normalizedHeight_translate_as_translatedHeight ω z)
  cases heq
  exact planeFill_translatedHeight (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hz seed hC hC'

lemma sameScale_predicate_normalizedHeight_translate (ω : Environment)
    {z : ℤ × ℤ} (hz : EvenFace z) (seed x : ℤ × ℤ)
    (hC : (complementComponent (normalizedHeight ω) (seed + z)).Finite)
    (hC' : (complementComponent (normalizedHeight (translate z ω)) seed).Finite)
    (t : ℝ) :
    (componentPotential (normalizedHeight (translate z ω)) seed hC' x ≠ 0 ∧
      t < dualRadius (normalizedHeight (translate z ω)) seed hC' ∧
      dualRadius (normalizedHeight (translate z ω)) seed hC' ≤ 2 * t) ↔
    (componentPotential (normalizedHeight ω) (seed + z) hC (x + z) ≠ 0 ∧
      t < dualRadius (normalizedHeight ω) (seed + z) hC ∧
      dualRadius (normalizedHeight ω) (seed + z) hC ≤ 2 * t) := by
  generalize hgen : normalizedHeight (translate z ω) = ht at hC' ⊢
  have heq : ht = translatedHeight (normalizedHeight ω) z :=
    hgen.symm.trans (normalizedHeight_translate_as_translatedHeight ω z)
  cases heq
  exact sameScale_predicate_translatedHeight (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hz seed x hC hC' t

/-- Real-valued summand covariance for the literal normalized heights. -/
lemma oddSpin_mul_componentPotential_normalizedHeight_translate (ω : Environment)
    {z : ℤ × ℤ} (hz : EvenFace z) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) (seed + z)).Finite)
    (hC' : (complementComponent (normalizedHeight (translate z ω)) seed).Finite)
    (x : ℤ × ℤ) :
    (oddSpin (normalizedHeight (translate z ω)) seed : ℝ) *
        (componentPotential (normalizedHeight (translate z ω)) seed hC' x : ℝ) =
      (oddSpin (normalizedHeight ω) (seed + z) : ℝ) *
        (componentPotential (normalizedHeight ω) (seed + z) hC (x + z) : ℝ) := by
  generalize hgen : normalizedHeight (translate z ω) = ht at hC' ⊢
  have heq : ht = translatedHeight (normalizedHeight ω) z :=
    hgen.symm.trans (normalizedHeight_translate_as_translatedHeight ω z)
  cases heq
  exact_mod_cast oddSpin_mul_componentPotential_translatedHeight
    (normalizedHeight_zero ω) (normalizedHeight_oneLipschitz ω)
    hz hseed hC hC' x

end ComponentTranslation
end SquareIce
