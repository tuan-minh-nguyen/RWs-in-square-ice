import SquareIce.RaySpinka.Finite.FiniteHeight
import SquareIce.TorusLimit.ZeroWindingWeakLimit
import SquareIce.Components.Signs.SpinSigns

/-!
# Crossing/sign mechanisms for the DCHLRR height RSW argument

This module isolates the part of DCHLRR Lemma 2.4 which does not require a
Jordan-curve theorem.  A path in an `|h| ≥ m` level set has constant sign when
each step changes height by less than `2*m`.  Consequently an absolute-height
crossing is a positive or a negative crossing.  Under height-flip invariance,
this gives the exact measure bound used at the start of the RSW proof.

For an ordinary homomorphism path the step bound follows from
`|h(u)-h(v)| = 1`.  The same argument applies to diagonal paths at level two
when every diagonal step has height increment at most two.  No planar duality,
crossing-probability lower bound, renormalization, or B1/B2 dichotomy is
asserted here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.HeightRSW

open SquareIce.RaySpinka FiniteColoringModel

noncomputable section

/-- A nonempty path from `A` to `B`, contained in `D`, satisfying `P`
pointwise and having successive vertices related by `r`. -/
def IsCrossingPath {V : Type*} (D A B : Set V) (r : V → V → Prop)
    (P : V → Prop) (γ : List V) : Prop :=
  ∃ hne : γ ≠ [], γ.head hne ∈ A ∧ γ.getLast hne ∈ B ∧
    (∀ z ∈ γ, z ∈ D ∧ P z) ∧ γ.IsChain r

/-- Existence of a crossing path for the pointwise predicate `P`. -/
def Crossing {V : Type*} (D A B : Set V) (r : V → V → Prop)
    (P : V → Prop) : Prop :=
  ∃ γ : List V, IsCrossingPath D A B r P γ

private lemma isCrossingPath_imp {V : Type*} {D A B : Set V} {r : V → V → Prop}
    {P Q : V → Prop} (hPQ : ∀ z, P z → Q z) {γ : List V}
    (hγ : IsCrossingPath D A B r P γ) : IsCrossingPath D A B r Q γ := by
  obtain ⟨hne, hhead, hlast, hD, hchain⟩ := hγ
  exact ⟨hne, hhead, hlast, fun z hz => ⟨(hD z hz).1, hPQ z (hD z hz).2⟩,
    hchain⟩

private lemma crossing_imp {V : Type*} {D A B : Set V} {r : V → V → Prop}
    {P Q : V → Prop} (hPQ : ∀ z, P z → Q z) :
    Crossing D A B r P → Crossing D A B r Q := by
  rintro ⟨γ, hγ⟩
  exact ⟨γ, isCrossingPath_imp hPQ hγ⟩

private lemma positive_of_head {V : Type*} {r : V → V → Prop} {h : V → ℤ}
    {m : ℤ} (hstep : ∀ {u v}, r u v → |h u - h v| < 2 * m) :
    ∀ {a : V} {l : List V}, m ≤ h a → (a :: l).IsChain r →
      (∀ z ∈ a :: l, m ≤ |h z|) → ∀ z ∈ a :: l, m ≤ h z := by
  intro a l
  induction l generalizing a with
  | nil =>
      intro ha _ _ z hz
      simp only [List.mem_singleton] at hz
      simpa [hz] using ha
  | cons b l ih =>
      intro ha hchain habs
      have hab : r a b := (List.isChain_cons_cons.mp hchain).1
      have hbabs : m ≤ |h b| := habs b (by simp)
      have hb : m ≤ h b := by
        rcases abs_cases (h b) with ⟨hb', _⟩ | ⟨hb', _⟩
        · rwa [hb'] at hbabs
        · rw [hb'] at hbabs
          have hlt := (abs_lt.mp (hstep hab)).2
          omega
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact ih hb (List.isChain_cons_cons.mp hchain).2
          (fun w hw => habs w (by simp [hw])) z (by simp [hz])

private lemma negative_of_head {V : Type*} {r : V → V → Prop} {h : V → ℤ}
    {m : ℤ} (hstep : ∀ {u v}, r u v → |h u - h v| < 2 * m) :
    ∀ {a : V} {l : List V}, h a ≤ -m → (a :: l).IsChain r →
      (∀ z ∈ a :: l, m ≤ |h z|) → ∀ z ∈ a :: l, h z ≤ -m := by
  intro a l ha hchain habs
  have hstep' : ∀ {u v : V}, r u v → |(-h u) - (-h v)| < 2 * m := by
    intro u v huv
    have heq : (-h u) - (-h v) = -(h u - h v) := by abel
    rw [heq, abs_neg]
    exact hstep huv
  have hpos := positive_of_head (h := fun z => -h z) hstep'
    (a := a) (l := l) (by omega) hchain
    (fun z hz => by simpa only [abs_neg] using habs z hz)
  intro z hz
  have hz' := hpos z hz
  change m ≤ -h z at hz'
  omega

/-- **DCHLRR Lemma 2.4, sign mechanism.**  If every path step changes the
height by less than `2*m`, every `|h| ≥ m` crossing has one constant sign. -/
theorem absCrossing_iff_pos_or_neg {V : Type*} (D A B : Set V)
    (r : V → V → Prop) (h : V → ℤ) (m : ℤ) (hm : 0 < m)
    (hstep : ∀ {u v}, r u v → |h u - h v| < 2 * m) :
    Crossing D A B r (fun z => m ≤ |h z|) ↔
      Crossing D A B r (fun z => m ≤ h z) ∨
        Crossing D A B r (fun z => h z ≤ -m) := by
  constructor
  · rintro ⟨γ, hγ⟩
    cases γ with
    | nil =>
        obtain ⟨hne, _⟩ := hγ
        exact (hne rfl).elim
    | cons a l =>
        obtain ⟨hne, hhead, hlast, hD, hchain⟩ := hγ
        have habs : ∀ z ∈ a :: l, m ≤ |h z| := fun z hz => (hD z hz).2
        rcases abs_cases (h a) with ⟨ha, _⟩ | ⟨ha, _⟩
        · left
          refine ⟨a :: l, hne, hhead, hlast,
            fun z hz => ⟨(hD z hz).1, ?_⟩, hchain⟩
          have hahead : m ≤ h a := by
            have h := habs a (by simp)
            rwa [ha] at h
          have hp := positive_of_head (h := h) (r := r) (m := m) hstep
            (a := a) (l := l) hahead hchain habs
          exact hp z hz
        · right
          refine ⟨a :: l, hne, hhead, hlast,
            fun z hz => ⟨(hD z hz).1, ?_⟩, hchain⟩
          have hahead : h a ≤ -m := by
            have hheadAbs := habs a (by simp)
            rw [ha] at hheadAbs
            omega
          have hn := negative_of_head (h := h) (r := r) (m := m) hstep
            (a := a) (l := l) hahead hchain habs
          exact hn z hz
  · intro hc
    rcases hc with hc | hc
    · exact crossing_imp (fun z hz => hz.trans (le_abs_self _)) hc
    · exact crossing_imp (fun z hz => by
        have hnonpos : h z ≤ 0 := by omega
        rw [abs_of_nonpos hnonpos]
        omega) hc

/-- The event of an ordinary `|h| ≥ m` crossing on a sample space. -/
def absCrossingEvent {α V : Type*} (D A B : Set V) (r : V → V → Prop)
    (height : α → V → ℤ) (m : ℤ) : Set α :=
  {x | Crossing D A B r (fun z => m ≤ |height x z|)}

/-- The event of an ordinary crossing with `h ≥ m` on a sample space. -/
def posCrossingEvent {α V : Type*} (D A B : Set V) (r : V → V → Prop)
    (height : α → V → ℤ) (m : ℤ) : Set α :=
  {x | Crossing D A B r (fun z => m ≤ height x z)}

/-- The event of an ordinary crossing with `h ≤ -m` on a sample space. -/
def negCrossingEvent {α V : Type*} (D A B : Set V) (r : V → V → Prop)
    (height : α → V → ℤ) (m : ℤ) : Set α :=
  {x | Crossing D A B r (fun z => height x z ≤ -m)}

/-- Set-level form of the sign dichotomy. -/
theorem absCrossingEvent_eq_union {α V : Type*} (D A B : Set V)
    (r : V → V → Prop) (height : α → V → ℤ) (m : ℤ) (hm : 0 < m)
    (hstep : ∀ x {u v}, r u v → |height x u - height x v| < 2 * m) :
    absCrossingEvent D A B r height m =
      posCrossingEvent D A B r height m ∪ negCrossingEvent D A B r height m := by
  ext x
  exact absCrossing_iff_pos_or_neg D A B r (height x) m hm (hstep x)

/-- Height negation transports the positive event exactly to the negative
one. -/
theorem negCrossingEvent_eq_preimage {α V : Type*} (D A B : Set V)
    (r : V → V → Prop) (height : α → V → ℤ) (e : α ≃ α)
    (he : ∀ x z, height (e x) z = -height x z) (m : ℤ) :
    negCrossingEvent D A B r height m =
      e ⁻¹' posCrossingEvent D A B r height m := by
  ext x
  simp only [negCrossingEvent, posCrossingEvent, Set.mem_ofPred_eq,
    Set.mem_preimage, Crossing, IsCrossingPath]
  constructor <;> rintro ⟨γ, hne, hhead, hlast, hD, hchain⟩ <;>
    refine ⟨γ, hne, hhead, hlast, fun z hz => ⟨(hD z hz).1, ?_⟩, hchain⟩
  · have hz' := (hD z hz).2
    rw [he]
    omega
  · have hz' := (hD z hz).2
    rw [he] at hz'
    omega

/-- **RSW sign-flip estimate.**  A flip-invariant measure gives an absolute
crossing probability at most twice the positive crossing probability.  The
positive and negative events may overlap, so this is deliberately not an
equality. -/
theorem absCrossing_measureReal_le_two_mul_pos {α V : Type*}
    [MeasurableSpace α] (μ : Measure α) (D A B : Set V)
    (r : V → V → Prop) (height : α → V → ℤ) (e : α ≃ α) (m : ℤ) (hm : 0 < m)
    (he : ∀ x z, height (e x) z = -height x z)
    (heMeas : Measurable e)
    (hposMeas : MeasurableSet (posCrossingEvent D A B r height m))
    (hmap : Measure.map e μ = μ)
    (hstep : ∀ x {u v}, r u v → |height x u - height x v| < 2 * m) :
    μ.real (absCrossingEvent D A B r height m) ≤
      2 * μ.real (posCrossingEvent D A B r height m) := by
  have hneg : μ.real (negCrossingEvent D A B r height m) =
      μ.real (posCrossingEvent D A B r height m) := by
    rw [negCrossingEvent_eq_preimage D A B r height e he m]
    have h := congrArg (fun ν : Measure α => ν.real
      (posCrossingEvent D A B r height m)) hmap
    rw [map_measureReal_apply heMeas hposMeas] at h
    exact h
  rw [absCrossingEvent_eq_union D A B r height m hm hstep]
  calc
    μ.real (posCrossingEvent D A B r height m ∪
        negCrossingEvent D A B r height m) ≤
        μ.real (posCrossingEvent D A B r height m) +
          μ.real (negCrossingEvent D A B r height m) := measureReal_union_le _ _
    _ = 2 * μ.real (posCrossingEvent D A B r height m) := by rw [hneg]; ring

/-- On a zero-even domain every internal-boundary vertex is even, so the
0/1 alternating boundary condition is precisely the zero boundary condition. -/
def EvenInternalBoundary (D : Finset (ℤ × ℤ)) : Prop :=
  ∀ z : D, z ∈ internalBoundary D → EvenVertex z.1

/-- Negation of a height preserves ordinary homomorphism steps. -/
def zeroEvenHeightNeg (D : Finset (ℤ × ℤ)) (hD : EvenInternalBoundary D)
    (h : FiniteHeight.Height01 D) : FiniteHeight.Height01 D := by
  refine ⟨fun v => -h.1 v, ?_, ?_⟩
  · intro v w hvw
    have hh := h.2.1 v w hvw
    have heq : (-h.1 v) - (-h.1 w) = -(h.1 v - h.1 w) := by abel
    change |(-h.1 v) - (-h.1 w)| = 1
    rw [heq, abs_neg, hh]
  · intro v hv
    have hb := h.2.2 v hv
    have he := hD v hv
    change -h.1 v = FiniteHeight.height01 v
    rw [hb]
    simp [FiniteHeight.height01, he]

/-- Height flip is an involutive equivalence of the zero-even height space. -/
def zeroEvenHeightEquiv (D : Finset (ℤ × ℤ)) (hD : EvenInternalBoundary D) :
    FiniteHeight.Height01 D ≃ FiniteHeight.Height01 D where
  toFun := zeroEvenHeightNeg D hD
  invFun := zeroEvenHeightNeg D hD
  left_inv h := by
    apply Subtype.ext
    funext v
    simp [zeroEvenHeightNeg]
  right_inv h := by
    apply Subtype.ext
    funext v
    simp [zeroEvenHeightNeg]

/-- The finite height spaces use their discrete measurable structure. -/
noncomputable instance height01MeasurableSpace (D : Finset (ℤ × ℤ)) :
    MeasurableSpace (FiniteHeight.Height01 D) := ⊤

/-- Every set of finite heights is measurable. -/
instance height01MeasurableSingletonClass (D : Finset (ℤ × ℤ)) :
    MeasurableSingletonClass (FiniteHeight.Height01 D) := ⟨fun _ => trivial⟩

/-- The normalized uniform measure on the actual zero-even finite height
space.  Exterior connectivity and an exterior anchor are used exactly as in
the existing finite-height equivalence, to construct the finite nonempty
instance. -/
noncomputable def zeroEvenUniformMeasure (D : Finset (ℤ × ℤ))
    (hExt : FiniteHeight.ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    Measure (FiniteHeight.Height01 D) := by
  classical
  letI : Fintype (FiniteHeight.Height01 D) := FiniteHeight.height01Fintype D a ha
  letI : Nonempty (FiniteHeight.Height01 D) :=
    ⟨(FiniteHeight.heightColorEquiv D hExt a ha).symm
      (alternatingSquareLatticeColoring D (by decide))⟩
  exact (PMF.uniformOfFintype (FiniteHeight.Height01 D)).toMeasure

/-- The constructed finite height law is normalized, with no default or
improper measure hidden behind the definition. -/
theorem zeroEvenUniformMeasure_isProbability (D : Finset (ℤ × ℤ))
    (hExt : FiniteHeight.ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    IsProbabilityMeasure (zeroEvenUniformMeasure D hExt a ha) := by
  let : Fintype (FiniteHeight.Height01 D) := FiniteHeight.height01Fintype D a ha
  let : Nonempty (FiniteHeight.Height01 D) :=
    ⟨(FiniteHeight.heightColorEquiv D hExt a ha).symm
      (alternatingSquareLatticeColoring D (by decide))⟩
  change IsProbabilityMeasure (PMF.uniformOfFintype (FiniteHeight.Height01 D)).toMeasure
  infer_instance

private lemma zeroEvenUniformMeasure_map_flip (D : Finset (ℤ × ℤ))
    (hExt : FiniteHeight.ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D)
    (hD : EvenInternalBoundary D) :
    Measure.map (zeroEvenHeightEquiv D hD) (zeroEvenUniformMeasure D hExt a ha) =
      zeroEvenUniformMeasure D hExt a ha := by
  let : Fintype (FiniteHeight.Height01 D) := FiniteHeight.height01Fintype D a ha
  let : Nonempty (FiniteHeight.Height01 D) :=
    ⟨(FiniteHeight.heightColorEquiv D hExt a ha).symm
      (alternatingSquareLatticeColoring D (by decide))⟩
  exact TorusLimit.uniformPmfMeasure_map_equiv (zeroEvenHeightEquiv D hD)

/-- Ordinary square-lattice adjacency on a finite domain subtype. -/
def OrdinaryAdjacent {D : Finset (ℤ × ℤ)} (v w : D) : Prop :=
  ColoringAdjacent v.1 w.1

/-- The absolute-height crossing event for the actual zero-even height law. -/
def zeroEvenAbsCrossingEvent (D : Finset (ℤ × ℤ))
    (A B : Set D) (m : ℤ) : Set (FiniteHeight.Height01 D) :=
  absCrossingEvent Set.univ A B OrdinaryAdjacent (fun h v => h.1 v) m

/-- The positive-height crossing event for the actual zero-even height law. -/
def zeroEvenPosCrossingEvent (D : Finset (ℤ × ℤ))
    (A B : Set D) (m : ℤ) : Set (FiniteHeight.Height01 D) :=
  posCrossingEvent Set.univ A B OrdinaryAdjacent (fun h v => h.1 v) m

/-- **Zero-even uniform-height sign estimate.**  For every finite
exterior-connected zero-even domain and every pair of target sets, the uniform
probability of an ordinary `|h| ≥ m` crossing is at most twice that of an
ordinary `h ≥ m` crossing. -/
theorem zeroEven_absCrossing_le_two_mul_pos (D : Finset (ℤ × ℤ))
    (hExt : FiniteHeight.ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D)
    (hD : EvenInternalBoundary D) (A B : Set D) (m : ℤ) (hm : 0 < m) :
    (zeroEvenUniformMeasure D hExt a ha).real (zeroEvenAbsCrossingEvent D A B m) ≤
      2 * (zeroEvenUniformMeasure D hExt a ha).real
        (zeroEvenPosCrossingEvent D A B m) := by
  let e := zeroEvenHeightEquiv D hD
  have he : ∀ (x : FiniteHeight.Height01 D) (z : D),
      (e x).1 z = -x.1 z := by
    intro x z
    rfl
  have hmap : Measure.map e (zeroEvenUniformMeasure D hExt a ha) =
      zeroEvenUniformMeasure D hExt a ha :=
    zeroEvenUniformMeasure_map_flip D hExt a ha hD
  apply absCrossing_measureReal_le_two_mul_pos
    (zeroEvenUniformMeasure D hExt a ha) Set.univ A B OrdinaryAdjacent
    (fun h v => h.1 v) e m hm he Measurable.of_discrete
    MeasurableSet.of_discrete hmap
  intro x u v huv
  rw [x.2.1 u v huv]
  omega

/-- The full-plane height extension, restricted in the path geometry to the
finite domain.  It agrees with the finite height there and makes diagonal
increment estimates available without assuming that a diagonal's intermediate
axis neighbour belongs to the domain. -/
def zeroEvenExtendedHeight (D : Finset (ℤ × ℤ))
    (h : FiniteHeight.Height01 D) (v : D) : ℤ :=
  FiniteHeight.extendHeight D h v.1

/-- Diagonal square-lattice adjacency on a finite domain subtype. -/
def DiagonalAdjacentOn {D : Finset (ℤ × ℤ)} (v w : D) : Prop :=
  DiagonalAdjacent v.1 w.1

/-- The absolute-height diagonal-crossing event at level `m`. -/
def zeroEvenDiagonalAbsCrossingEvent (D : Finset (ℤ × ℤ))
    (A B : Set D) (m : ℤ) : Set (FiniteHeight.Height01 D) :=
  absCrossingEvent Set.univ A B DiagonalAdjacentOn (zeroEvenExtendedHeight D) m

/-- The positive-height diagonal-crossing event at level `m`. -/
def zeroEvenDiagonalPosCrossingEvent (D : Finset (ℤ × ℤ))
    (A B : Set D) (m : ℤ) : Set (FiniteHeight.Height01 D) :=
  posCrossingEvent Set.univ A B DiagonalAdjacentOn (zeroEvenExtendedHeight D) m

/-- **Zero-even uniform-height diagonal sign estimate.**  At level `m ≥ 2`,
the uniform probability of a diagonal `|h| ≥ m` crossing is at most twice that
of a diagonal `h ≥ m` crossing. -/
theorem zeroEven_diagonalAbsCrossing_le_two_mul_pos (D : Finset (ℤ × ℤ))
    (hExt : FiniteHeight.ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D)
    (hD : EvenInternalBoundary D) (A B : Set D) (m : ℤ) (hm : 2 ≤ m) :
    (zeroEvenUniformMeasure D hExt a ha).real
        (zeroEvenDiagonalAbsCrossingEvent D A B m) ≤
      2 * (zeroEvenUniformMeasure D hExt a ha).real
        (zeroEvenDiagonalPosCrossingEvent D A B m) := by
  let e := zeroEvenHeightEquiv D hD
  have he : ∀ (x : FiniteHeight.Height01 D) (z : D),
      zeroEvenExtendedHeight D (e x) z = -zeroEvenExtendedHeight D x z := by
    intro x z
    have he' : (e x).1 z = -x.1 z := by rfl
    simpa only [zeroEvenExtendedHeight, FiniteHeight.extendHeight, z.2, dif_pos]
      using he'
  have hmap : Measure.map e (zeroEvenUniformMeasure D hExt a ha) =
      zeroEvenUniformMeasure D hExt a ha :=
    zeroEvenUniformMeasure_map_flip D hExt a ha hD
  apply absCrossing_measureReal_le_two_mul_pos
    (zeroEvenUniformMeasure D hExt a ha) Set.univ A B DiagonalAdjacentOn
    (zeroEvenExtendedHeight D) e m (by omega) he Measurable.of_discrete
    MeasurableSet.of_discrete hmap
  intro x u v huv
  have hd := diagonal_height_step
    ((isHeight_iff_oneLipschitz _).mp (FiniteHeight.extendHeight_isHeight D x)) huv
  have habs : |zeroEvenExtendedHeight D x u - zeroEvenExtendedHeight D x v| ≤ 2 := by
    rw [abs_sub_comm]
    change |FiniteHeight.extendHeight D x v.1 -
      FiniteHeight.extendHeight D x u.1| ≤ 2
    rcases hd with hd | hd | hd <;> rw [hd] <;> norm_num
  have habs' := habs
  omega

end
end SquareIce.RaySpinka.HeightRSW
