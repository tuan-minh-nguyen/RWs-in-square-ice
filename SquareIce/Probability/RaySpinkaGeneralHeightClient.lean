import SquareIce.Probability.RaySpinkaGeneralHeight

/-!
# Clients for the general-domain height algebra

The first family is deliberately special: it uses the globally defined linear
height.  The second checks the anchored equivalence on a literal finite vertex
set.  Neither client is used as evidence for arbitrary simply connected sets.
-/

namespace SquareIce.RaySpinkaGeneralHeight.Client

open SquareIce SquareIce.RaySpinkaGeneralHeight SimpleGraph

/-- The linear height on exactly the vertices of `D`. -/
def linearHeightOn (D : Set (ℤ × ℤ)) : D → ℤ :=
  fun v => (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2

/-- Its modulo-three colouring. -/
def linearColoringOn (D : Set (ℤ × ℤ)) : D → ZMod 3 :=
  fun v => ((linearHeightOn D v : ℤ) : ZMod 3)

theorem linearHeightOn_isHeightOn (D : Set (ℤ × ℤ)) :
    IsHeightOn D (linearHeightOn D) := by
  have hh : IsHeight (fun v : ℤ × ℤ => v.1 + v.2) := by
    intro v
    constructor <;> simp [east, north]
  intro v w hvw
  exact (isHeight_iff_adjacent _).mp hh v w hvw

theorem linearColoringOn_isProperColoringOn (D : Set (ℤ × ℤ)) :
    IsProperColoringOn D (linearColoringOn D) :=
  heightOn_isProperColoringOn (linearHeightOn_isHeightOn D)

theorem linearColoringOn_colorCurlFreeOn (D : Set (ℤ × ℤ)) :
    ColorCurlFreeOn D (linearColoringOn D) :=
  colorCurlFreeOn_of_heightOn (linearColoringOn_isProperColoringOn D)
    (linearHeightOn_isHeightOn D) (fun _ => rfl)

/-- A nontrivial arbitrary-subdomain client of the existence and uniqueness
interface, for the particular globally extendible linear colouring only. -/
theorem existsUnique_linearHeightOn {D : Set (ℤ × ℤ)}
    (hconn : (latticeGraph.induce D).Preconnected) (a : D) :
    ∃! h : D → ℤ, IsHeightOn D h ∧ h a = linearHeightOn D a ∧
      ∀ v, ((h v : ℤ) : ZMod 3) = linearColoringOn D v := by
  exact existsUnique_heightOn_of_colorCurlFreeOn hconn
    (linearColoringOn_isProperColoringOn D) a (linearHeightOn D a) rfl
    (linearColoringOn_colorCurlFreeOn D)

/-- The origin singleton as an actual finite subset of the square lattice. -/
def originDomain : Set (ℤ × ℤ) := {(0, 0)}

/-- Its unique vertex, used as the anchor. -/
def originAnchor : originDomain := ⟨(0, 0), rfl⟩

instance : Subsingleton originDomain where
  allEq u v := by
    apply Subtype.ext
    have hu : (u : ℤ × ℤ) = (0, 0) := u.2
    have hv : (v : ℤ × ℤ) = (0, 0) := v.2
    exact hu.trans hv.symm

theorem originDomain_preconnected :
    (latticeGraph.induce originDomain).Preconnected := by
  intro u v
  rw [Subsingleton.elim u v]

theorem originDomain_colorCurlFreeOn (c : originDomain → ZMod 3) :
    ColorCurlFreeOn originDomain c := by
  intro v p
  cases p with
  | nil => rfl
  | cons h p => exact (h.ne (Subsingleton.elim _ _)).elim

/-- The anchored height/colouring equivalence is executable on the finite
origin domain for every integer anchor value. -/
noncomputable def originAnchoredHeightColoringEquiv (h₀ : ℤ) :
    AnchoredHeight originDomain originAnchor h₀ ≃
      AnchoredColoringAtCast originDomain originAnchor h₀ :=
  anchoredHeightColoringEquiv originDomain_preconnected originAnchor h₀
    (fun c _ _ => originDomain_colorCurlFreeOn c)

end SquareIce.RaySpinkaGeneralHeight.Client
