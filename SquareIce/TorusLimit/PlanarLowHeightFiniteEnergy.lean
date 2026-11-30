import SquareIce.TorusLimit.E8PlanarHeightFibre
import SquareIce.TorusLimit.GeometricPartialCircuitEvents

set_option warningAsError true

/-!
# Uniform low-height finite energy on a planar square-ice fibre

The planar exterior-height fibre is a finite distributive lattice under
pointwise maxima and minima. Uniform counting measure therefore satisfies
Harris/FKG for decreasing events. Reflection about a homogeneous boundary
level also gives a factor-two marginal bound for each one-face lower event.
Together these facts yield a `2 ^ m` counting bound for a simultaneous
low-height event on `m` faces.

No signed agreement-circuit estimate is asserted here. In particular, an
exact signed open diagonal is not a monotone height event.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlanarLowHeightFiniteEnergy

open InfiniteVolume GeometricPartialCircuit

variable {L : ℕ} [NeZero L]

/-- Ordinary uniform-count Harris inequality for two decreasing events on a
finite distributive lattice. -/
theorem natCard_mul_natCard_le_natCard_inter
    {α : Type*} [Fintype α] [DistribLattice α] (U V : Set α)
    (hU : DecreasingEvent U) (hV : DecreasingEvent V) :
    Nat.card U * Nat.card V ≤ Fintype.card α * Nat.card ↥(U ∩ V) := by
  classical
  let f := fun a => -U.indicator (fun _ => (1 : ℝ)) a
  let g := fun a => -V.indicator (fun _ => (1 : ℝ)) a
  have hf : Monotone f := monotone_neg_indicator_of_decreasing hU
  have hg : Monotone g := monotone_neg_indicator_of_decreasing hV
  have hbase : ∀ F G : α → ℝ, 0 ≤ F → 0 ≤ G → Monotone F → Monotone G →
      (∑ a : α, (1 : ℝ) * F a) * (∑ a : α, (1 : ℝ) * G a) ≤
        (∑ a : α, (1 : ℝ)) * ∑ a, (1 : ℝ) * (F a * G a) := by
    intro F G hF hG hFm hGm
    exact fkg F G (fun _ : α => (1 : ℝ)) (fun _ => zero_le_one)
      hF hG hFm hGm (fun _ _ => by simp)
  have h := weighted_fkg_of_monotone_of_nonneg_version (fun _ : α => (1 : ℝ))
    hbase f g hf hg
  have hsum (A : Set α) :
      (∑ a : α, A.indicator (fun _ => (1 : ℝ)) a) = (Nat.card A : ℝ) := by
    simp only [Set.indicator_apply]
    rw [Finset.sum_boole]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hprod :
      (∑ a : α, (f a * g a)) = (Nat.card ↥(U ∩ V) : ℝ) := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases haU : a ∈ U <;> by_cases haV : a ∈ V <;>
      simp [f, g, Set.indicator_apply, haU, haV]
  change (∑ a : α, 1 * f a) * (∑ a : α, 1 * g a) ≤
    (∑ a : α, (1 : ℝ)) * (∑ a : α, 1 * (f a * g a)) at h
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hprod] at h
  have hfneg : (∑ a : α, f a) = -(Nat.card U : ℝ) := by
    rw [← hsum]
    exact Finset.sum_neg_distrib _
  have hgneg : (∑ a : α, g a) = -(Nat.card V : ℝ) := by
    rw [← hsum]
    exact Finset.sum_neg_distrib _
  rw [hfneg, hgneg, neg_mul_neg] at h
  exact_mod_cast h

/-- Two elements of the same planar fibre have the same parity at every
face. The common exterior makes their values at the origin agree, so the
usual normalized-height parity theorem applies after subtracting that value. -/
theorem planarHeightFibre_modEq_two (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) (f g : PlanarHeightFibre D a) (x : Lattice) :
    f.1 x ≡ g.1 x [ZMOD 2] := by
  have hzero : f.1 0 = g.1 0 := by
    rw [f.2.2 0 (fun h => D.origin_outside h.1),
      g.2.2 0 (fun h => D.origin_outside h.1)]
  let F : Lattice → ℤ := fun z => f.1 z - f.1 0
  let G : Lattice → ℤ := fun z => g.1 z - g.1 0
  have hF0 : F 0 = 0 := by simp [F]
  have hG0 : G 0 = 0 := by simp [G]
  have hF : OneLipschitz F := by
    intro y z hyz
    simpa only [F, sub_sub_sub_cancel_right] using f.2.1 y z hyz
  have hG : OneLipschitz G := by
    intro y z hyz
    simpa only [G, sub_sub_sub_cancel_right] using g.2.1 y z hyz
  have hFmod := height_modEq_two hF0 hF x
  have hGmod := height_modEq_two hG0 hG x
  have hdiff : F x ≡ G x [ZMOD 2] := hFmod.trans hGmod.symm
  have hsum := hdiff.add (show f.1 0 ≡ g.1 0 [ZMOD 2] from by rw [hzero])
  simpa only [F, G, sub_add_cancel] using hsum

/-- The fixed-exterior planar height carrier as a sublattice of integer
functions. -/
def planarHeightFibreSublattice (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) : Sublattice (Lattice → ℤ) where
  carrier := {f | OneLipschitz f ∧ ∀ x ∉ planarInterior D, f x = twoGaugeHeight a x}
  supClosed' := by
    intro f hf g hg
    refine ⟨?_, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
    intro x y hxy
    exact (abs_max_min_sub_eq_one
      (planarHeightFibre_modEq_two D a ⟨f, hf⟩ ⟨g, hg⟩ x)
      (planarHeightFibre_modEq_two D a ⟨f, hf⟩ ⟨g, hg⟩ y)
      (hf.1 x y hxy) (hg.1 x y hxy)).1
  infClosed' := by
    intro f hf g hg
    refine ⟨?_, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
    intro x y hxy
    exact (abs_max_min_sub_eq_one
      (planarHeightFibre_modEq_two D a ⟨f, hf⟩ ⟨g, hg⟩ x)
      (planarHeightFibre_modEq_two D a ⟨f, hf⟩ ⟨g, hg⟩ y)
      (hf.1 x y hxy) (hg.1 x y hxy)).2

/-- Pointwise order and lattice operations on the actual planar fibre. -/
noncomputable instance planarHeightFibreDistribLattice
    (D : PolarDomain L) (a : ZeroWindingEnvironment L × Bool) :
    DistribLattice (PlanarHeightFibre D a) :=
  inferInstanceAs (DistribLattice ↥(planarHeightFibreSublattice D a))

@[simp] theorem planarHeightFibre_sup_apply (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) (f g : PlanarHeightFibre D a) (x : Lattice) :
    (f ⊔ g).1 x = max (f.1 x) (g.1 x) := rfl

@[simp] theorem planarHeightFibre_inf_apply (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) (f g : PlanarHeightFibre D a) (x : Lattice) :
    (f ⊓ g).1 x = min (f.1 x) (g.1 x) := rfl

/-- The event that the height at one specified face is at most `k`. -/
def lowHeightEvent (D : PolarDomain L) (a : ZeroWindingEnvironment L × Bool)
    (x : Lattice) (k : ℤ) : Set (PlanarHeightFibre D a) :=
  {f | f.1 x ≤ k}

/-- Simultaneous low-height events on a finite set of faces. -/
def lowHeightFamily (D : PolarDomain L) (a : ZeroWindingEnvironment L × Bool)
    (s : Finset Lattice) (k : ℤ) : Set (PlanarHeightFibre D a) :=
  {f | ∀ x ∈ s, f.1 x ≤ k}

theorem decreasing_lowHeightEvent (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) (x : Lattice) (k : ℤ) :
    DecreasingEvent (lowHeightEvent D a x k) := by
  intro f g hfg hg
  exact le_trans (hfg x) hg

theorem decreasing_lowHeightFamily (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) (s : Finset Lattice) (k : ℤ) :
    DecreasingEvent (lowHeightFamily D a s k) := by
  intro f g hfg hg x hx
  exact le_trans (hfg x) (hg x hx)

@[simp] theorem lowHeightFamily_empty (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) (k : ℤ) :
    lowHeightFamily D a ∅ k = Set.univ := by
  ext f
  simp [lowHeightFamily]

theorem lowHeightFamily_insert (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) {s : Finset Lattice} {x : Lattice}
    (hx : x ∉ s) (k : ℤ) :
    lowHeightFamily D a (insert x s) k = lowHeightFamily D a s k ∩ lowHeightEvent D a x k := by
  ext f
  simp only [lowHeightFamily, lowHeightEvent, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Finset.mem_insert]
  constructor
  · intro h
    exact ⟨fun y hy => h y (Or.inr hy), h x (Or.inl rfl)⟩
  · rintro ⟨hs, hx'⟩ y (rfl | hy)
    · exact hx'
    · exact hs y hy

/-- The reference exterior itself, viewed as a planar completion. -/
def referencePlanarHeightFibre (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) : PlanarHeightFibre D a :=
  ⟨twoGaugeHeight a, oneLipschitz_twoGaugeHeight a, fun _ _ => rfl⟩

/-- A representative is not planar-interior when the neighbouring face of an
interior representative leaves the planar interior; in fact it is outside the
whole polar interior. -/
theorem not_inside_of_adjacent_planarInterior {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) {x y : Lattice}
    (hxy : Adjacent x y) (hx : x ∈ planarInterior D) (hy : y ∉ planarInterior D) :
    ¬ D.Inside y := by
  have h := (representatives_of_adjacent_inside hD hxy hx.1).1
  have hyr : vertexRep L (vertexMod L y) = y := by
    rw [hx.2, sub_self] at h
    exact (sub_eq_zero.mp h.symm).symm
  exact fun hi => hy ⟨hi, hyr⟩

/-- Reflect a completion about the homogeneous reference level in the planar
interior, leaving its literal exterior unchanged. -/
noncomputable def reflectPlanarHeight (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a) : Lattice → ℤ := by
  classical
  exact fun x => if x ∈ planarInterior D then
    2 * twoGaugeHeight a D.plusFace - f.1 x else f.1 x

@[simp] theorem reflectPlanarHeight_inside {D : PolarDomain L}
    {a : ZeroWindingEnvironment L × Bool} {f : PlanarHeightFibre D a}
    {x : Lattice} (hx : x ∈ planarInterior D) :
    reflectPlanarHeight D a f x = 2 * twoGaugeHeight a D.plusFace - f.1 x := by
  simp [reflectPlanarHeight, hx]

@[simp] theorem reflectPlanarHeight_outside {D : PolarDomain L}
    {a : ZeroWindingEnvironment L × Bool} {f : PlanarHeightFibre D a}
    {x : Lattice} (hx : x ∉ planarInterior D) :
    reflectPlanarHeight D a f x = f.1 x := by
  simp [reflectPlanarHeight, hx]

/-- Unit increments are preserved across every interior/exterior seam by the
one-level homogeneous boundary condition. -/
theorem oneLipschitz_reflectPlanarHeight {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a))
    (f : PlanarHeightFibre D a) : OneLipschitz (reflectPlanarHeight D a f) := by
  have mixed (x y : Lattice) (hxy : Adjacent x y)
      (hx : x ∈ planarInterior D) (hy : y ∉ planarInterior D) :
      |reflectPlanarHeight D a f x - reflectPlanarHeight D a f y| = 1 := by
    have hyI : ¬ D.Inside y := not_inside_of_adjacent_planarInterior hD hxy hx hy
    have hyb := D.adjacent_boundary x y hxy hx.1 hyI
    have hfy : f.1 y = twoGaugeHeight a D.plusFace := by
      rw [f.2.2 y hy]
      exact ha.level_eq y hyb
    rw [reflectPlanarHeight_inside hx, reflectPlanarHeight_outside hy, hfy]
    rw [show 2 * twoGaugeHeight a D.plusFace - f.1 x - twoGaugeHeight a D.plusFace =
      -(f.1 x - twoGaugeHeight a D.plusFace) by ring, abs_neg]
    have h := f.2.1 x y hxy
    rwa [hfy] at h
  intro x y hxy
  by_cases hx : x ∈ planarInterior D <;> by_cases hy : y ∈ planarInterior D
  · rw [reflectPlanarHeight_inside hx, reflectPlanarHeight_inside hy]
    rw [show (2 * twoGaugeHeight a D.plusFace - f.1 x) -
      (2 * twoGaugeHeight a D.plusFace - f.1 y) = -(f.1 x - f.1 y) by ring,
      abs_neg]
    exact f.2.1 x y hxy
  · exact mixed x y hxy hx hy
  · rw [abs_sub_comm]
    exact mixed y x (adjacent_symm hxy) hy hx
  · rw [reflectPlanarHeight_outside hx, reflectPlanarHeight_outside hy]
    exact f.2.1 x y hxy

/-- Reflection as a map of the actual planar fibre. -/
noncomputable def planarReflection {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a))
    (f : PlanarHeightFibre D a) : PlanarHeightFibre D a :=
  ⟨reflectPlanarHeight D a f, oneLipschitz_reflectPlanarHeight hD ha f,
    fun x hx => (reflectPlanarHeight_outside hx).trans (f.2.2 x hx)⟩

@[simp] theorem planarReflection_apply_inside {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a))
    (f : PlanarHeightFibre D a) {x : Lattice} (hx : x ∈ planarInterior D) :
    (planarReflection hD ha f).1 x = 2 * twoGaugeHeight a D.plusFace - f.1 x := by
  change reflectPlanarHeight D a f x = _
  exact reflectPlanarHeight_inside hx

@[simp] theorem planarReflection_apply_outside {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a))
    (f : PlanarHeightFibre D a) {x : Lattice} (hx : x ∉ planarInterior D) :
    (planarReflection hD ha f).1 x = f.1 x := by
  change reflectPlanarHeight D a f x = _
  exact reflectPlanarHeight_outside hx

/-- Reflection is an involution of the planar fibre. -/
theorem planarReflection_involution {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a))
    (f : PlanarHeightFibre D a) :
    planarReflection hD ha (planarReflection hD ha f) = f := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ planarInterior D
  · rw [planarReflection_apply_inside hD ha _ hx,
      planarReflection_apply_inside hD ha _ hx]
    ring
  · rw [planarReflection_apply_outside hD ha _ hx,
      planarReflection_apply_outside hD ha _ hx]

/-- Reflection as an equivalence of the actual finite planar fibre. -/
noncomputable def planarReflectionEquiv {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a)) :
    PlanarHeightFibre D a ≃ PlanarHeightFibre D a where
  toFun := planarReflection hD ha
  invFun := planarReflection hD ha
  left_inv := planarReflection_involution hD ha
  right_inv := planarReflection_involution hD ha

/-- The selected even spin is preserved by reflection about a level in
`4 * ℤ`. This is preservation, not spin reversal. -/
theorem evenSpin_planarReflection {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a))
    (f : PlanarHeightFibre D a) {x : Lattice}
    (hx : x ∈ planarInterior D) (hxe : EvenFace x) :
    evenSpin (planarReflection hD ha f).1 x = evenSpin f.1 x := by
  obtain ⟨t, ht⟩ := ha.level_dvd
  have href : Even (twoGaugeHeight a x) := by
    have he := even_height (zeroWindingHeight a.1).1.2.1
      (zeroWindingHeight a.1).1.2.2 hxe
    rcases a with ⟨ω, g⟩
    cases g
    · simpa only [twoGaugeHeight_apply_false] using he
    · rw [twoGaugeHeight_apply_true]
      exact he.add (by decide)
  have hmod := planarHeightFibre_modEq_two D a f (referencePlanarHeightFibre D a) x
  have hfe : Even (f.1 x) := by
    rw [Int.ModEq] at hmod
    rw [Int.even_iff] at href ⊢
    change twoGaugeHeight a x % 2 = 0 at href
    change f.1 x % 2 = twoGaugeHeight a x % 2 at hmod
    omega
  unfold evenSpin
  rw [planarReflection_apply_inside hD ha f hx]
  change signPow ((2 * twoGaugeHeight a D.plusFace - f.1 x) / 2) = signPow (f.1 x / 2)
  have hq : (2 * twoGaugeHeight a D.plusFace - f.1 x) / 2 =
      4 * t - f.1 x / 2 := by
    obtain ⟨m, hm⟩ := hfe
    omega
  rw [hq]
  rcases Int.even_or_odd (f.1 x / 2) with hs | hs
  · have hs0 := hs
    obtain ⟨u, hu⟩ := hs
    have hn : Even (4 * t - f.1 x / 2) := ⟨2 * t - u, by omega⟩
    rw [signPow_of_even hs0, signPow_of_even hn]
  · have hs0 := hs
    obtain ⟨u, hu⟩ := hs
    have hn : Odd (4 * t - f.1 x / 2) := ⟨2 * t - u - 1, by omega⟩
    rw [signPow_of_odd hs0, signPow_of_odd hn]

/-- At any face, either the original completion or its reflection has height
at most the homogeneous level. This yields the uniform factor-two marginal
bound for a lower one-face event. -/
theorem natCard_le_two_mul_natCard_lowHeightEvent {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a)) (x : Lattice)
    (hx : x ∈ planarInterior D) :
    Nat.card (PlanarHeightFibre D a) ≤
      2 * Nat.card (lowHeightEvent D a x (twoGaugeHeight a D.plusFace)) := by
  classical
  let _ : Finite (PlanarHeightFibre D a) :=
    Finite.of_equiv _ (planarHeightFibreEquiv hD a).symm
  let k := twoGaugeHeight a D.plusFace
  let map : PlanarHeightFibre D a →
      ↥(lowHeightEvent D a x k) ⊕ ↥(lowHeightEvent D a x k) := fun f =>
    if hf : f.1 x ≤ k then Sum.inl ⟨f, hf⟩ else
      Sum.inr ⟨planarReflection hD ha f, by
        change (planarReflection hD ha f).1 x ≤ k
        rw [planarReflection_apply_inside hD ha _ hx]
        dsimp [k]
        omega⟩
  have hinj : Function.Injective map := by
    intro f g hfg
    by_cases hf : f.1 x ≤ k <;> by_cases hg : g.1 x ≤ k
    · have h := hfg
      simp only [map, dif_pos hf, dif_pos hg, Sum.inl.injEq] at h
      exact congrArg Subtype.val h
    · simp only [map, dif_pos hf, dif_neg hg, reduceCtorEq] at hfg
    · simp only [map, dif_neg hf, dif_pos hg, reduceCtorEq] at hfg
    · have h := hfg
      simp only [map, dif_neg hf, dif_neg hg, Sum.inr.injEq] at h
      apply (planarReflectionEquiv hD ha).injective
      change planarReflection hD ha f = planarReflection hD ha g
      exact congrArg Subtype.val h
  have hcard := Nat.card_le_card_of_injective map hinj
  simpa only [Nat.card_sum, two_mul] using hcard

/-- Uniform `2 ^ m` finite-energy counting bound for simultaneous low
heights on any finite set of faces. Equality with a homogeneous exterior and
its planar fibre is literal; no marginal or association premise is input. -/
theorem natCard_le_two_pow_natCard_lowHeightFamily {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a))
    (s : Finset Lattice) (hs : ∀ x ∈ s, x ∈ planarInterior D) :
    Nat.card (PlanarHeightFibre D a) ≤
      2 ^ s.card * Nat.card (lowHeightFamily D a s (twoGaugeHeight a D.plusFace)) := by
  classical
  let _ : Finite (PlanarHeightFibre D a) :=
    Finite.of_equiv _ (planarHeightFibreEquiv hD a).symm
  let _ : Fintype (PlanarHeightFibre D a) := Fintype.ofFinite _
  let _ : Nonempty (PlanarHeightFibre D a) := ⟨referencePlanarHeightFibre D a⟩
  have hN : 0 < Nat.card (PlanarHeightFibre D a) := Nat.card_pos
  revert hs
  induction s using Finset.induction_on with
  | empty =>
      intro _
      rw [lowHeightFamily_empty]
      simp only [Finset.card_empty, pow_zero, one_mul, Nat.card_univ]
      exact le_rfl
  | @insert x s hx ih =>
      intro hs
      rw [lowHeightFamily_insert D a hx, Finset.card_insert_of_notMem hx]
      have hmar := natCard_le_two_mul_natCard_lowHeightEvent hD ha x
        (hs x (Finset.mem_insert_self x s))
      have hassoc := natCard_mul_natCard_le_natCard_inter
        (lowHeightFamily D a s (twoGaugeHeight a D.plusFace))
        (lowHeightEvent D a x (twoGaugeHeight a D.plusFace))
        (decreasing_lowHeightFamily D a s _) (decreasing_lowHeightEvent D a x _)
      rw [← Nat.card_eq_fintype_card] at hassoc
      have hstep : Nat.card (lowHeightFamily D a s (twoGaugeHeight a D.plusFace)) ≤
          2 * Nat.card ↥(lowHeightFamily D a s (twoGaugeHeight a D.plusFace) ∩
            lowHeightEvent D a x (twoGaugeHeight a D.plusFace)) := by
        nlinarith
      calc
        Nat.card (PlanarHeightFibre D a) ≤
            2 ^ s.card * Nat.card (lowHeightFamily D a s (twoGaugeHeight a D.plusFace)) :=
          ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
        _ ≤ 2 ^ s.card * (2 * Nat.card ↥(lowHeightFamily D a s
              (twoGaugeHeight a D.plusFace) ∩ lowHeightEvent D a x
              (twoGaugeHeight a D.plusFace))) := Nat.mul_le_mul_left _ hstep
        _ = 2 ^ (s.card + 1) * Nat.card ↥(lowHeightFamily D a s
              (twoGaugeHeight a D.plusFace) ∩ lowHeightEvent D a x
              (twoGaugeHeight a D.plusFace)) := by rw [pow_succ]; ring

/-- The explicit inverse-power lower ratio, with `η = 1 / 2`. -/
theorem inv_two_pow_le_natCard_lowHeightFamily_div {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a))
    (s : Finset Lattice) (hs : ∀ x ∈ s, x ∈ planarInterior D) :
    ((2 : ℝ) ^ s.card)⁻¹ ≤
      (Nat.card (lowHeightFamily D a s (twoGaugeHeight a D.plusFace)) : ℝ) /
        (Nat.card (PlanarHeightFibre D a) : ℝ) := by
  have hcard := natCard_le_two_pow_natCard_lowHeightFamily hD ha s hs
  let _ : Finite (PlanarHeightFibre D a) :=
    Finite.of_equiv _ (planarHeightFibreEquiv hD a).symm
  let _ : Nonempty (PlanarHeightFibre D a) := ⟨referencePlanarHeightFibre D a⟩
  have hN : (0 : ℝ) < Nat.card (PlanarHeightFibre D a) := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (PlanarHeightFibre D a))
  have hp : (0 : ℝ) < (2 : ℝ) ^ s.card := by positivity
  rw [inv_eq_one_div, div_le_div_iff₀ hp hN]
  have hcast : (Nat.card (PlanarHeightFibre D a) : ℝ) ≤
      (Nat.card (lowHeightFamily D a s (twoGaugeHeight a D.plusFace)) : ℝ) *
        (2 : ℝ) ^ s.card := by
    exact_mod_cast (show Nat.card (PlanarHeightFibre D a) ≤
      Nat.card (lowHeightFamily D a s (twoGaugeHeight a D.plusFace)) * 2 ^ s.card by
        simpa only [mul_comm] using hcard)
  simpa only [one_mul] using hcast

/-- Geometric shape of a self-avoiding circuit in the ordinary nearest-neighbour
face graph. The closing vertex is the sole repetition. -/
def AdjacentCircuitShape (γ : List Lattice) : Prop :=
  γ.IsChain Adjacent ∧ γ.head? = γ.getLast? ∧ γ.dropLast.Nodup ∧ 5 ≤ γ.length

/-- An ordinary adjacent-face circuit all of whose vertices lie below the
homogeneous level. This is deliberately not called a signed agreement circuit. -/
def LowHeightAdjacentCircuit (f : Lattice → ℤ) (k : ℤ) (γ : List Lattice) : Prop :=
  AdjacentCircuitShape γ ∧ γ.Forall (fun x => f x ≤ k)

/-- The simultaneous low-height event contains the fixed-shape low adjacent
circuit event. -/
theorem lowHeightFamily_subset_lowHeightAdjacentCircuit {D : PolarDomain L}
    {a : ZeroWindingEnvironment L × Bool} {γ : List Lattice}
    (C : AdjacentCircuitShape γ) (k : ℤ) :
    lowHeightFamily D a γ.toFinset k ⊆
      {f : PlanarHeightFibre D a | LowHeightAdjacentCircuit f.1 k γ} := by
  intro f hf
  refine ⟨C, List.forall_iff_forall_mem.mpr ?_⟩
  intro x hx
  exact hf x (List.mem_toFinset.mpr hx)

/-- Uniform counting lower bound for a fixed ordinary low adjacent circuit. -/
theorem natCard_le_two_pow_natCard_lowHeightAdjacentCircuit {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D)
    {a : ZeroWindingEnvironment L × Bool}
    (ha : Homogeneous.BoundaryHeight D (twoGaugeHeight a))
    {γ : List Lattice} (C : AdjacentCircuitShape γ)
    (hs : ∀ x ∈ γ, x ∈ planarInterior D) :
    Nat.card (PlanarHeightFibre D a) ≤
      2 ^ γ.toFinset.card * Nat.card
        {f : PlanarHeightFibre D a |
          LowHeightAdjacentCircuit f.1 (twoGaugeHeight a D.plusFace) γ} := by
  classical
  let _ : Finite (PlanarHeightFibre D a) :=
    Finite.of_equiv _ (planarHeightFibreEquiv hD a).symm
  have hfamily := natCard_le_two_pow_natCard_lowHeightFamily hD ha γ.toFinset
    (fun x hx => hs x (List.mem_toFinset.mp hx))
  have hsub := lowHeightFamily_subset_lowHeightAdjacentCircuit (D := D) (a := a)
    C (twoGaugeHeight a D.plusFace)
  have hcard : Nat.card (lowHeightFamily D a γ.toFinset (twoGaugeHeight a D.plusFace)) ≤
      Nat.card {f : PlanarHeightFibre D a |
        LowHeightAdjacentCircuit f.1 (twoGaugeHeight a D.plusFace) γ} := by
    apply Nat.card_le_card_of_injective
      (fun f => ⟨f.1, hsub f.2⟩ : ↥(lowHeightFamily D a γ.toFinset
          (twoGaugeHeight a D.plusFace)) →
        ↥{f : PlanarHeightFibre D a |
          LowHeightAdjacentCircuit f.1 (twoGaugeHeight a D.plusFace) γ})
    intro f g hfg
    apply Subtype.ext
    exact congrArg (fun z : {f : PlanarHeightFibre D a |
      LowHeightAdjacentCircuit f.1 (twoGaugeHeight a D.plusFace) γ} => z.1) hfg
  exact hfamily.trans (Nat.mul_le_mul_left _ hcard)

/-- A smallest closed adjacent-face square, translated by `seed`. -/
def unitAdjacentLoop (seed : Lattice) : List Lattice :=
  [seed + (0, 0), seed + (1, 0), seed + (1, 1), seed + (0, 1), seed + (0, 0)]

/-- Exact small-case certificate for the ordinary adjacent circuit shape. -/
theorem adjacentCircuitShape_unitAdjacentLoop (seed : Lattice) :
    AdjacentCircuitShape (unitAdjacentLoop seed) := by
  norm_num [AdjacentCircuitShape, unitAdjacentLoop, Adjacent, Prod.ext_iff]

end SquareIce.TorusLimit.DKKLMAuxiliary.PlanarLowHeightFiniteEnergy
