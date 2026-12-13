import SquareIce.Components.Signs.Flip

/-!
# Component flips on actual square-ice arrow environments

The height/environment equivalence turns a bounded component reversal into a
valid ice configuration.  The explicit box-locality statement is useful for a
later DLO proof: outside it, both arrow coordinates are literally unchanged.
-/

open Classical
namespace SquareIce

/-- Reverse a bounded complementary component of an actual arrow environment. -/
noncomputable def environmentComponentFlip (ω : Environment) {seed : ℤ × ℤ}
    (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) : Environment :=
  arrowOfHeight (componentFlip (normalizedHeight ω) seed hC)
    (componentFlip_oneLipschitz (normalizedHeight_zero ω)
      (normalizedHeight_oneLipschitz ω) hseed hC)

lemma normalizedHeight_environmentComponentFlip (ω : Environment) {seed : ℤ × ℤ}
    (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    normalizedHeight (environmentComponentFlip ω hseed hC) =
      componentFlip (normalizedHeight ω) seed hC := by
  symm
  apply normalizedHeight_unique
  · exact componentFlip_zero _ _ _ (normalizedHeight_zero ω)
  · exact arrowOfHeight_rep _ _

lemma componentPotential_eq_zero_of_outside (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) {z : ℤ × ℤ}
    (hz : OutsideBox (finiteCoordinateBound hC) z) :
    componentPotential h seed hC z = 0 := by
  by_contra hn
  have hsupp := componentPotential_support h seed hC hn
  exact not_mem_box_of_outside hz hsupp

/-- Both coordinates of the flipped arrow configuration coincide with the
original whenever the three faces used by the two arrows lie outside the
canonical finite potential box. -/
theorem environmentComponentFlip_eq_of_outside (ω : Environment)
    {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (x : ℤ × ℤ)
    (hx : OutsideBox (finiteCoordinateBound hC) x)
    (hx1 : OutsideBox (finiteCoordinateBound hC) (x - (1, 0)))
    (hx2 : OutsideBox (finiteCoordinateBound hC) (x - (0, 1))) :
    (environmentComponentFlip ω hseed hC).omega1 x = ω.omega1 x ∧
      (environmentComponentFlip ω hseed hC).omega2 x = ω.omega2 x := by
  let h := normalizedHeight ω
  let χ := componentPotential h seed hC
  let τ := oddSpin h seed
  have hpx : χ x = 0 := componentPotential_eq_zero_of_outside h seed hC hx
  have hpx1 : χ (x - (1, 0)) = 0 := componentPotential_eq_zero_of_outside h seed hC hx1
  have hpx2 : χ (x - (0, 1)) = 0 := componentPotential_eq_zero_of_outside h seed hC hx2
  have hr := normalizedHeight_rep ω x
  constructor
  · change componentFlip h seed hC x - componentFlip h seed hC (x - (0, 1)) = ω.omega1 x
    rw [hr.1]
    dsimp only [componentFlip]
    change h x - 2 * τ * (χ x - χ 0) -
      (h (x - (0, 1)) - 2 * τ * (χ (x - (0, 1)) - χ 0)) = h x - h (x - (0, 1))
    rw [hpx, hpx2]
    ring
  · change componentFlip h seed hC (x - (1, 0)) - componentFlip h seed hC x = ω.omega2 x
    rw [hr.2]
    dsimp only [componentFlip]
    change h (x - (1, 0)) - 2 * τ * (χ (x - (1, 0)) - χ 0) -
      (h x - 2 * τ * (χ x - χ 0)) = h (x - (1, 0)) - h x
    rw [hpx, hpx1]
    ring

private lemma componentFlip_congr {h h' : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hC : (complementComponent h seed).Finite)
    (hC' : (complementComponent h' seed).Finite) (heq : h = h') (z : ℤ × ℤ) :
    componentFlip h seed hC z = componentFlip h' seed hC' z := by
  subst h'
  rfl

/-- The induced operation is an involution on actual arrow environments. -/
theorem environmentComponentFlip_environmentComponentFlip (ω : Environment)
    {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (hC' : (complementComponent (componentFlip (normalizedHeight ω) seed hC) seed).Finite) :
    environmentComponentFlip (environmentComponentFlip ω hseed hC) hseed
      (by rw [normalizedHeight_environmentComponentFlip ω hseed hC]; exact hC') = ω := by
  let ω' := environmentComponentFlip ω hseed hC
  let hC₁ : (complementComponent (normalizedHeight ω') seed).Finite := by
    rw [normalizedHeight_environmentComponentFlip ω hseed hC]
    exact hC'
  change environmentComponentFlip ω' hseed hC₁ = ω
  have hnh : normalizedHeight (environmentComponentFlip ω' hseed hC₁) =
      normalizedHeight ω := by
    funext z
    calc
      normalizedHeight (environmentComponentFlip ω' hseed hC₁) z =
          componentFlip (normalizedHeight ω') seed hC₁ z :=
        congrFun (normalizedHeight_environmentComponentFlip ω' hseed hC₁) z
      _ = componentFlip (componentFlip (normalizedHeight ω) seed hC) seed hC' z :=
        componentFlip_congr hC₁ hC' (normalizedHeight_environmentComponentFlip ω hseed hC) z
      _ = normalizedHeight ω z :=
        componentFlip_componentFlip (normalizedHeight_zero ω)
          (normalizedHeight_oneLipschitz ω) hseed hC hC' z
  apply Environment.ext
  · funext x
    have hd := (normalizedHeight_rep (environmentComponentFlip ω' hseed hC₁) x).1
    have ho := (normalizedHeight_rep ω x).1
    rw [hnh] at hd
    exact hd.trans ho.symm
  · funext x
    have hd := (normalizedHeight_rep (environmentComponentFlip ω' hseed hC₁) x).2
    have ho := (normalizedHeight_rep ω x).2
    rw [hnh] at hd
    exact hd.trans ho.symm

end SquareIce
