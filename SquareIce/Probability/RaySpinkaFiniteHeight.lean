import SquareIce.Probability.RaySpinkaFinite

/-!
# Alternating-boundary finite height/coloring correspondence

Ray--Spinka, Proper 3-colorings of Z² are Bernoulli, Section 3.1.
https://arxiv.org/abs/2004.00028

This repaired candidate has been elaborated in a private, non-integrated
copy. The exterior connectivity hypothesis is nearest-neighbour connectivity
of the complement. The finite 0/1 height law is the one in Section 3.1.
It still does not prove the arbitrary-boundary simply connected lifting
theorem, Theorem 3.1, or the full-plane law identification. The separately
accepted FiniteAlternating version strengthens the domain hypothesis to
connectedness of both the domain and its complement.

-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.FiniteHeight
open SquareIce SquareIce.RaySpinka FiniteColoringModel

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Symmetry of the nearest-neighbor relation. -/
private lemma adj_symm {v w : ℤ × ℤ} (h : ColoringAdjacent v w) :
    ColoringAdjacent w v := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

/-- An inside vertex next to the complement belongs to the internal boundary. -/
lemma boundary_of_adjacent_outside {D : Finset (ℤ × ℤ)} {z w : ℤ × ℤ}
    (hz : z ∈ D) (hw : w ∉ D) (hzw : ColoringAdjacent z w) :
    (⟨z, hz⟩ : D) ∈ internalBoundary D := by
  rw [mem_internalBoundary]
  rcases hzw with h | h | h | h
  · exact Or.inl (by simpa [h] using hw)
  · apply Or.inr (Or.inr (Or.inl ?_))
    have heq : west z = w := by
      apply Prod.ext <;> simp [west, east, Prod.ext_iff] at h ⊢ <;> omega
    simpa [heq] using hw
  · exact Or.inr (Or.inl (by simpa [h] using hw))
  · apply Or.inr (Or.inr (Or.inr ?_))
    have heq : south z = w := by
      apply Prod.ext <;> simp [south, north, Prod.ext_iff] at h ⊢ <;> omega
    simpa [heq] using hw

/-- The full-plane 0/1 boundary height, with the paper's parity. -/
def height01 (z : ℤ × ℤ) : ℤ := if EvenVertex z then 0 else 1

lemma height01_color (z : ℤ × ℤ) :
    (height01 z : ZMod 3) = alternatingColor 0 1 z := by
  by_cases hz : EvenVertex z <;> simp [height01, alternatingColor, hz]

lemma height01_isHeight : IsHeight height01 := by
  rw [isHeight_iff_adjacent]
  intro z w hzw
  have hp := evenVertex_iff_not_of_adjacent hzw
  by_cases hz : EvenVertex z
  · have hw := hp.mp hz
    simp [height01, hz, hw]
  · have hw : EvenVertex w := by
      by_contra h
      exact hz (hp.mpr h)
    simp [height01, hz, hw]

/-- Extend a finite coloring by its prescribed alternating exterior. -/
def extendColor (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) (z : ℤ × ℤ) : ZMod 3 :=
  if hz : z ∈ D then c.1 ⟨z, hz⟩ else alternatingColor 0 1 z

lemma extendColor_proper (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) :
    IsProperColoring (extendColor D c) := by
  rw [isProperColoring_iff_adjacent]
  intro z w hzw
  by_cases hz : z ∈ D
  · by_cases hw : w ∈ D
    · simpa [extendColor, hz, hw] using c.2.1 ⟨z, hz⟩ ⟨w, hw⟩ hzw
    · have hb := c.2.2 ⟨z, hz⟩ (boundary_of_adjacent_outside hz hw hzw)
      simp only [extendColor, dif_pos hz, dif_neg hw]
      rw [hb]
      exact alternatingColor_ne_of_adjacent (by decide : (0 : ZMod 3) ≠ 1) hzw
  · by_cases hw : w ∈ D
    · have hb := c.2.2 ⟨w, hw⟩ (boundary_of_adjacent_outside hw hz (adj_symm hzw))
      simp only [extendColor, dif_neg hz, dif_pos hw]
      rw [hb]
      exact alternatingColor_ne_of_adjacent (by decide : (0 : ZMod 3) ≠ 1) hzw
    · simpa [extendColor, hz, hw] using
        alternatingColor_ne_of_adjacent (by decide : (0 : ZMod 3) ≠ 1) hzw

/-- Heights with equal residues at neighboring vertices have equal increments. -/
private lemma equal_step {h g : ℤ × ℤ → ℤ} (hh : IsHeight h) (hg : IsHeight g)
    {z w : ℤ × ℤ} (hzw : ColoringAdjacent z w)
    (hz : (h z : ZMod 3) = (g z : ZMod 3))
    (hw : (h w : ZMod 3) = (g w : ZMod 3)) :
    h z - h w = g z - g w := by
  apply eq_of_abs_one_of_cast_eq
    ((isHeight_iff_adjacent h).mp hh z w hzw)
    ((isHeight_iff_adjacent g).mp hg z w hzw)
  simp only [Int.cast_sub, hz, hw]

/-- Full-plane uniqueness also holds with the base value prescribed at any vertex. -/
lemma height_ext_of_color_of_base {h g : ℤ × ℤ → ℤ}
    (hh : IsHeight h) (hg : IsHeight g)
    (hc : ∀ z, (h z : ZMod 3) = (g z : ZMod 3))
    (a : ℤ × ℤ) (ha : h a = g a) : h = g := by
  let d : ℤ := h (0, 0) - g (0, 0)
  have hd : (d : ZMod 3) = 0 := by simp [d, hc (0, 0)]
  let h' : ℤ × ℤ → ℤ := fun z => h z - d
  have hh' : IsHeight h' := by
    intro z
    constructor
    · change |(h (east z) - d) - (h z - d)| = 1
      rw [show (h (east z) - d) - (h z - d) = h (east z) - h z by ring]
      exact (hh z).1
    · change |(h (north z) - d) - (h z - d)| = 1
      rw [show (h (north z) - d) - (h z - d) = h (north z) - h z by ring]
      exact (hh z).2
  have heq : h' = g := height_ext_of_mod_three hh' hg
    (fun z => by simp [h', Int.cast_sub, hd, hc z]) (by dsimp [h', d]; ring)
  have hbase := congrFun heq a
  change h a - d = g a at hbase
  have hd0 : d = 0 := by omega
  funext z
  have hz := congrFun heq z
  change h z - d = g z at hz
  simpa [hd0] using hz

/-- Lift the extended coloring, fixing the value at any vertex `a` outside D. -/
def extendLift (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) (a : ℤ × ℤ) : ℤ × ℤ → ℤ :=
  let c' := fun z => extendColor D c z - extendColor D c (0, 0)
  fun z => lift c' 0 z - lift c' 0 a + height01 a

private lemma shiftedColor_proper (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) :
    IsProperColoring (fun z => extendColor D c z - extendColor D c (0, 0)) := by
  intro z
  constructor
  · intro h
    exact (extendColor_proper D c z).1 (sub_left_inj.mp h)
  · intro h
    exact (extendColor_proper D c z).2 (sub_left_inj.mp h)

lemma extendLift_isHeight (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) (a : ℤ × ℤ) :
    IsHeight (extendLift D c a) := by
  let c' := fun z => extendColor D c z - extendColor D c (0, 0)
  have hh := lift_isHeight c' (shiftedColor_proper D c) 0
  intro z
  constructor
  · change |(lift c' 0 (east z) - lift c' 0 a + height01 a) -
      (lift c' 0 z - lift c' 0 a + height01 a)| = 1
    rw [show (lift c' 0 (east z) - lift c' 0 a + height01 a) -
      (lift c' 0 z - lift c' 0 a + height01 a) =
      lift c' 0 (east z) - lift c' 0 z by ring]
    exact (hh z).1
  · change |(lift c' 0 (north z) - lift c' 0 a + height01 a) -
      (lift c' 0 z - lift c' 0 a + height01 a)| = 1
    rw [show (lift c' 0 (north z) - lift c' 0 a + height01 a) -
      (lift c' 0 z - lift c' 0 a + height01 a) =
      lift c' 0 (north z) - lift c' 0 z by ring]
    exact (hh z).2

@[simp] lemma extendLift_base (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) (a : ℤ × ℤ) :
    extendLift D c a a = height01 a := by simp [extendLift]

lemma extendLift_color (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) (a : ℤ × ℤ) (ha : a ∉ D)
    (z : ℤ × ℤ) : (extendLift D c a z : ZMod 3) = extendColor D c z := by
  let c' := fun z => extendColor D c z - extendColor D c (0, 0)
  have h0 : ((0 : ℤ) : ZMod 3) = c' (0, 0) := by simp [c']
  have hc := lift_color c' (shiftedColor_proper D c) 0 h0
  have hbase : extendColor D c a = alternatingColor 0 1 a := by simp [extendColor, ha]
  change ((lift c' 0 z - lift c' 0 a + height01 a : ℤ) : ZMod 3) = _
  simp only [Int.cast_add, Int.cast_sub, hc, c', height01_color, hbase]
  ring

/-- Connectivity of the exterior, written in the nearest-neighbor relation. -/
def ExteriorConnected (D : Finset (ℤ × ℤ)) : Prop :=
  ∀ a b : ℤ × ℤ, a ∉ D → b ∉ D →
    Relation.ReflTransGen (fun z w => ColoringAdjacent z w ∧ z ∉ D ∧ w ∉ D) a b

lemma extendLift_exterior (D : Finset (ℤ × ℤ)) (hD : ExteriorConnected D)
    (c : Coloring (squareLatticeModel D 0 1)) (a : ℤ × ℤ) (ha : a ∉ D)
    (z : ℤ × ℤ) (hz : z ∉ D) : extendLift D c a z = height01 z := by
  have hpath := hD a z ha hz
  have hcolor (v : ℤ × ℤ) (hv : v ∉ D) :
      (extendLift D c a v : ZMod 3) = (height01 v : ZMod 3) := by
    rw [extendLift_color D c a ha, height01_color]
    simp [extendColor, hv]
  induction hpath with
  | refl => exact extendLift_base D c a
  | tail hp hstep ih =>
      have he := equal_step (extendLift_isHeight D c a) height01_isHeight
        hstep.1 (hcolor _ hstep.2.1) (hcolor _ hstep.2.2)
      have prev := ih hstep.2.1
      omega

lemma extendLift_boundary (D : Finset (ℤ × ℤ)) (hD : ExteriorConnected D)
    (c : Coloring (squareLatticeModel D 0 1)) (a : ℤ × ℤ) (ha : a ∉ D)
    (z : D) (hz : z ∈ internalBoundary D) : extendLift D c a z = height01 z := by
  have hcol : (extendLift D c a z : ZMod 3) = (height01 z : ZMod 3) := by
    rw [extendLift_color D c a ha, height01_color]
    simpa [extendColor, z.2, squareLatticeModel] using c.2.2 z hz
  have step (w : ℤ × ℤ) (hw : w ∉ D) (hzw : ColoringAdjacent z w) :
      extendLift D c a z = height01 z := by
    have he := extendLift_exterior D hD c a ha w hw
    have he' := equal_step (extendLift_isHeight D c a) height01_isHeight hzw
      hcol (by rw [he])
    omega
  rw [mem_internalBoundary] at hz
  rcases hz with h | h | h | h
  · exact step (east z) h (Or.inl rfl)
  · exact step (north z) h (Or.inr (Or.inr (Or.inl rfl)))
  · apply step (west z) h
    exact Or.inr (Or.inl (by rcases z with ⟨⟨x,y⟩, hz⟩; simp [east, west]))
  · apply step (south z) h
    exact Or.inr (Or.inr (Or.inr (by rcases z with ⟨⟨x,y⟩, hz⟩; simp [north, south])))

/-- The finite height functions with the exact 0/1 boundary values. -/
def Height01 (D : Finset (ℤ × ℤ)) :=
  {h : D → ℤ //
    (∀ v w : D, ColoringAdjacent v.1 w.1 → |h v - h w| = 1) ∧
    ∀ v ∈ internalBoundary D, h v = height01 v}

/-- Reduction modulo three defines the finite proper-coloring map. -/
def heightToColor (D : Finset (ℤ × ℤ)) (h : Height01 D) :
    Coloring (squareLatticeModel D 0 1) :=
  ⟨fun v => (h.1 v : ZMod 3), by
    constructor
    · intro v w hvw heq
      apply cast_ne_zero_of_abs_one (h.2.1 v w hvw)
      simp [Int.cast_sub, heq]
    · intro v hv
      change (h.1 v : ZMod 3) = alternatingColor 0 1 v
      rw [h.2.2 v hv, height01_color]⟩

/-- Extend a finite height with matching 0/1 boundary to the whole lattice. -/
def extendHeight (D : Finset (ℤ × ℤ)) (h : Height01 D) (z : ℤ × ℤ) : ℤ :=
  if hz : z ∈ D then h.1 ⟨z, hz⟩ else height01 z

lemma extendHeight_isHeight (D : Finset (ℤ × ℤ)) (h : Height01 D) :
    IsHeight (extendHeight D h) := by
  rw [isHeight_iff_adjacent]
  intro z w hzw
  by_cases hz : z ∈ D
  · by_cases hw : w ∈ D
    · simpa [extendHeight, hz, hw] using h.2.1 ⟨z, hz⟩ ⟨w, hw⟩ hzw
    · simp only [extendHeight, dif_pos hz, dif_neg hw]
      rw [h.2.2 ⟨z, hz⟩ (boundary_of_adjacent_outside hz hw hzw)]
      exact (isHeight_iff_adjacent height01).mp height01_isHeight z w hzw
  · by_cases hw : w ∈ D
    · simp only [extendHeight, dif_neg hz, dif_pos hw]
      rw [h.2.2 ⟨w, hw⟩ (boundary_of_adjacent_outside hw hz (adj_symm hzw))]
      exact (isHeight_iff_adjacent height01).mp height01_isHeight z w hzw
    · simpa [extendHeight, hz, hw] using
        (isHeight_iff_adjacent height01).mp height01_isHeight z w hzw

lemma extendHeight_color (D : Finset (ℤ × ℤ)) (h : Height01 D) (z : ℤ × ℤ) :
    (extendHeight D h z : ZMod 3) = extendColor D (heightToColor D h) z := by
  by_cases hz : z ∈ D
  · simp [extendHeight, extendColor, heightToColor, hz]
  · simp [extendHeight, extendColor, hz, height01_color]

lemma heightToColor_injective (D : Finset (ℤ × ℤ)) (a : ℤ × ℤ) (ha : a ∉ D) :
    Function.Injective (heightToColor D) := by
  intro h g hcol
  have heq := height_ext_of_color_of_base (extendHeight_isHeight D h)
    (extendHeight_isHeight D g) (fun z => by
      rw [extendHeight_color, extendHeight_color, hcol]) a (by simp [extendHeight, ha])
  apply Subtype.ext
  funext v
  simpa [extendHeight, v.2] using congrFun heq v.1

/-- Exterior connectivity supplies an exterior anchor, and injectivity into a
finite coloring space then makes the height space finite as well. -/
@[instance_reducible] noncomputable def height01Fintype
    (D : Finset (ℤ × ℤ)) (a : ℤ × ℤ) (ha : a ∉ D) : Fintype (Height01 D) := by
  classical
  letI := Finite.of_injective (heightToColor D) (heightToColor_injective D a ha)
  exact Fintype.ofFinite _

/-- The finite alternating-boundary correspondence, using exterior connectivity. -/
def heightColorEquiv (D : Finset (ℤ × ℤ)) (hD : ExteriorConnected D)
    (a : ℤ × ℤ) (ha : a ∉ D) :
    Height01 D ≃ Coloring (squareLatticeModel D 0 1) :=
  Equiv.ofBijective (heightToColor D) ⟨heightToColor_injective D a ha, by
    intro c
    let h : Height01 D := ⟨fun z => extendLift D c a z, by
      constructor
      · intro v w hvw
        exact (isHeight_iff_adjacent (extendLift D c a)).mp
          (extendLift_isHeight D c a) v w hvw
      · intro v hv
        exact extendLift_boundary D hD c a ha v hv⟩
    refine ⟨h, ?_⟩
    apply Subtype.ext
    funext v
    change (extendLift D c a v : ZMod 3) = c.1 v
    rw [extendLift_color D c a ha]
    simp [extendColor, v.2]⟩

/-- Uniform measures on finite equivalent types are transported exactly. -/
private lemma uniform_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  apply PMF.ext
  intro b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro x hx
    have hne : b ≠ e x := by
      intro h
      apply hx
      apply e.injective
      simpa using h.symm
    simp [hne]

/-- The exact finite uniform height law pushes forward to the finite uniform
proper-coloring law (Ray--Spinka Section 3.1). -/
theorem uniformHeightLaw_map_mod_three (D : Finset (ℤ × ℤ))
    (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    let e := heightColorEquiv D hD a ha
    letI : Fintype (Height01 D) := height01Fintype D a ha
    letI : Nonempty (Coloring (squareLatticeModel D 0 1)) :=
      squareLatticeColoringNonempty D (by decide)
    letI : Nonempty (Height01 D) := ⟨e.symm (Classical.choice inferInstance)⟩
    (PMF.uniformOfFintype (Height01 D)).map (heightToColor D) =
      squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1) := by
  let : Fintype (Height01 D) := height01Fintype D a ha
  let : Nonempty (Coloring (squareLatticeModel D 0 1)) :=
    squareLatticeColoringNonempty D (by decide)
  let : Nonempty (Height01 D) :=
    ⟨(heightColorEquiv D hD a ha).symm
      (alternatingSquareLatticeColoring D (by decide))⟩
  exact uniform_map_equiv (heightColorEquiv D hD a ha)

end
end SquareIce.RaySpinka.FiniteHeight

#print axioms SquareIce.RaySpinka.FiniteHeight.extendColor_proper
#print axioms SquareIce.RaySpinka.FiniteHeight.extendLift_boundary
#print axioms SquareIce.RaySpinka.FiniteHeight.heightColorEquiv
#print axioms SquareIce.RaySpinka.FiniteHeight.uniformHeightLaw_map_mod_three
