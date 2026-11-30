import SquareIce.Probability.RaySpinkaSignedCrossingSign

set_option warningAsError true

/-!
# Boundary pushing ingredients for the square-ice high-height argument

This module formalizes new finite steps behind DCKMO Proposition 2.6 on the
actual finite uniform signed planar height law.  An exact nonnegative boundary
`ξ` is compared with its global negation `-ξ`.  The height-flip equivalence and
signed comparison of boundary conditions give the factor-of-two comparison
between absolute and positive crossings.  We also construct the unique least
signed extension by the finite lattice meet.

The remaining conditional minimal-absolute-fibre and spatial-Markov steps of
Proposition 2.6, Theorem 1.7, the cylindrical free-energy input, and the
high-height theorem itself are not asserted here.

Mathematical source (no code reused):
Duminil-Copin--Karrila--Manolescu--Oulamara, *Delocalization of the height
function of the six-vertex model*, JEMS 26 (2024), Proposition 2.6 and
Section 4.3, DOI 10.4171/JEMS/1436, CC-BY-4.0.  The primary-source PDF is
recorded with its hash in `PROOF.md` in this member directory.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.SignedCrossingSign

noncomputable section

local instance propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- A singleton integer interval is the corresponding singleton set. -/
lemma integerInterval_self_int (a : ℤ) :
    IntegerInterval (a : EInt) (a : EInt) = {a} := by
  ext z
  simp only [IntegerInterval, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    exact le_antisymm (WithBotTop.coe_le_coe.mp h.2) (WithBotTop.coe_le_coe.mp h.1)
  · intro h
    exact h.symm ▸ ⟨le_rfl, le_rfl⟩

/-- Exact nonnegative boundary data, with no interval constraint away from `B`.
The source admissibility and parity conditions remain properties of the actual
`SignedHom` space rather than being silently postulated by this structure. -/
structure NonnegativeExactBoundary (D : Set Lattice) where
  B : Set D
  ξ : D → ℤ
  nonneg : ∀ v, v ∈ B → 0 ≤ ξ v

namespace NonnegativeExactBoundary

variable {D : Set Lattice} (X : NonnegativeExactBoundary D)

/-- The exact boundary data for `ξ`, split into its strictly positive and
zero parts as required by the literal planar absolute-height model. -/
def data : PlanarBoundaryData D where
  Bpos := {v | v ∈ X.B ∧ 0 < X.ξ v}
  Bsym := {v | v ∈ X.B ∧ X.ξ v = 0}
  lower v := if v ∈ X.B then (X.ξ v : EInt) else ⊤
  upper v := if v ∈ X.B then (X.ξ v : EInt) else ⊤
  ordered v := by
    by_cases hv : v ∈ X.B <;> simp [hv]
  disjoint := by
    rw [Set.disjoint_left]
    intro v hvpos hvsym
    simp only [Set.mem_ofPred_eq] at hvpos hvsym
    omega
  positive := by
    intro v hv z hz
    simp only [Set.mem_ofPred_eq] at hv
    change z ∈ IntegerInterval (if v ∈ X.B then (X.ξ v : EInt) else ⊤)
      (if v ∈ X.B then (X.ξ v : EInt) else ⊤) at hz
    simp only [if_pos hv.1, integerInterval_self_int, Set.mem_singleton_iff] at hz
    subst z
    exact hv.2
  symmetric := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [if_pos hv.1, hv.2]
    norm_num [integerInterval_self_int]

@[simp] lemma data_boundary : X.data.boundary = X.B := by
  ext v
  simp only [PlanarBoundaryData.boundary, data, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  · intro hv
    have hnonneg := X.nonneg v hv
    by_cases hp : 0 < X.ξ v
    · exact Or.inl ⟨hv, hp⟩
    · exact Or.inr ⟨hv, by omega⟩

/-- Signed compatibility with `data` is exactly the fixed boundary equation. -/
lemma signedCondition_data_iff (h : PlanarHeight D) :
    SignedCondition X.data h ↔ ∀ v ∈ X.B, h.1 v = X.ξ v := by
  rw [SignedCondition, data_boundary]
  constructor
  · intro hh v hv
    have hz := hh v hv
    change h.1 v ∈ IntegerInterval (if v ∈ X.B then (X.ξ v : EInt) else ⊤)
      (if v ∈ X.B then (X.ξ v : EInt) else ⊤) at hz
    simpa [hv, integerInterval_self_int] using hz
  · intro hh v hv
    change h.1 v ∈ IntegerInterval (if v ∈ X.B then (X.ξ v : EInt) else ⊤)
      (if v ∈ X.B then (X.ξ v : EInt) else ⊤)
    simp [hv, integerInterval_self_int, hh v hv]

/-- Exact nonnegative boundaries on the same set are ordered exactly as
their boundary functions.  This is the source order used by signed CBC. -/
lemma data_mono {Y : NonnegativeExactBoundary D}
    (hB : X.B = Y.B) (hXY : ∀ v ∈ X.B, X.ξ v ≤ Y.ξ v) :
    SignedBoundaryOrder X.data Y.data where
  boundary_eq := by rw [data_boundary, data_boundary, hB]
  lower_le v := by
    by_cases hv : v ∈ X.B
    · have hvY : v ∈ Y.B := hB ▸ hv
      change (if v ∈ X.B then (X.ξ v : EInt) else ⊤) ≤
        (if v ∈ Y.B then (Y.ξ v : EInt) else ⊤)
      rw [if_pos hv, if_pos hvY]
      exact WithBotTop.coe_le_coe.mpr (hXY v hv)
    · have hvY : v ∉ Y.B := by rwa [← hB]
      change (if v ∈ X.B then (X.ξ v : EInt) else ⊤) ≤
        (if v ∈ Y.B then (Y.ξ v : EInt) else ⊤)
      simp only [if_neg hv, if_neg hvY]
      exact le_rfl
  upper_le v := by
    by_cases hv : v ∈ X.B
    · have hvY : v ∈ Y.B := hB ▸ hv
      change (if v ∈ X.B then (X.ξ v : EInt) else ⊤) ≤
        (if v ∈ Y.B then (Y.ξ v : EInt) else ⊤)
      rw [if_pos hv, if_pos hvY]
      exact WithBotTop.coe_le_coe.mpr (hXY v hv)
    · have hvY : v ∉ Y.B := by rwa [← hB]
      change (if v ∈ X.B then (X.ξ v : EInt) else ⊤) ≤
        (if v ∈ Y.B then (Y.ξ v : EInt) else ⊤)
      simp only [if_neg hv, if_neg hvY]
      exact le_rfl

/-- The reflected boundary `t - ξ`, nonnegative when `t` dominates `ξ`. -/
def reflect (t : ℤ) (ht : ∀ v ∈ X.B, X.ξ v ≤ t) :
    NonnegativeExactBoundary D where
  B := X.B
  ξ v := t - X.ξ v
  nonneg v hv := by exact sub_nonneg.mpr (ht v hv)

/-- The translated boundary `t + ξ`, nonnegative when `t ≥ 0`. -/
def translate (t : ℤ) (ht : 0 ≤ t) : NonnegativeExactBoundary D where
  B := X.B
  ξ v := t + X.ξ v
  nonneg v hv := add_nonneg ht (X.nonneg v hv)

lemma reflect_le_translate {t : ℤ} (ht0 : 0 ≤ t) (ht : ∀ v ∈ X.B, X.ξ v ≤ t) :
    SignedBoundaryOrder (X.reflect t ht).data (X.translate t ht0).data := by
  apply (X.reflect t ht).data_mono (Y := X.translate t ht0) rfl
  intro v hv
  have hnonneg := X.nonneg v hv
  dsimp only [reflect, translate]
  omega

/-- On a finite domain some even nonnegative level dominates all boundary values. -/
lemma exists_even_dominating [Fintype D] :
    ∃ t : ℤ, Even t ∧ 0 ≤ t ∧ ∀ v ∈ X.B, X.ξ v ≤ t := by
  classical
  let s : ℤ := ∑ v : D, |X.ξ v|
  refine ⟨2 * s, ⟨s, by ring⟩, by dsimp [s]; positivity, ?_⟩
  intro v hv
  have hle : |X.ξ v| ≤ s := by
    dsimp [s]
    exact Finset.single_le_sum (fun w _ => abs_nonneg (X.ξ w)) (Finset.mem_univ v)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  rw [abs_of_nonneg (X.nonneg v hv)] at hle
  omega

end NonnegativeExactBoundary


/-- Reflection of a planar height about the even level `t/2`. -/
def heightReflect {D : Set Lattice} (t : ℤ) (ht : Even t)
    (h : PlanarHeight D) : PlanarHeight D where
  val v := t - h.1 v
  property := by
    constructor
    · intro v w hvw
      have heq : (t - h.1 v) - (t - h.1 w) = h.1 w - h.1 v := by ring
      change |(t - h.1 v) - (t - h.1 w)| = 1
      rw [heq, abs_sub_comm]
      exact h.2.1 hvw
    · intro v hv
      exact Even.sub ht (h.2.2 v hv)

/-- Translation of a planar height by an even integer. -/
def heightTranslate {D : Set Lattice} (c : ℤ) (hc : Even c)
    (h : PlanarHeight D) : PlanarHeight D where
  val v := h.1 v + c
  property := by
    constructor
    · intro v w hvw
      have heq : (h.1 v + c) - (h.1 w + c) = h.1 v - h.1 w := by ring
      change |(h.1 v + c) - (h.1 w + c)| = 1
      rw [heq]
      exact h.2.1 hvw
    · intro v hv
      exact Even.add (h.2.2 v hv) hc

/-- Reflection transports the exact `ξ` law exactly to the `t-ξ` law. -/
def reflectEquiv {D : Set Lattice} (X : NonnegativeExactBoundary D)
    (t : ℤ) (ht : ∀ v ∈ X.B, X.ξ v ≤ t) (hteven : Even t) :
    SignedHom X.data ≃ SignedHom (X.reflect t ht).data where
  toFun h := ⟨heightReflect t hteven h.1, by
    apply ((X.reflect t ht).signedCondition_data_iff _).mpr
    intro v hv
    have hh := X.signedCondition_data_iff h.1 |>.mp h.2 v hv
    change t - h.1.1 v = t - X.ξ v
    rw [hh]⟩
  invFun g := ⟨heightReflect t hteven g.1, by
    apply (X.signedCondition_data_iff _).mpr
    intro v hv
    have hg := (X.reflect t ht).signedCondition_data_iff g.1 |>.mp g.2 v hv
    change t - g.1.1 v = X.ξ v
    dsimp only [NonnegativeExactBoundary.reflect] at hg
    omega⟩
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    dsimp only [heightReflect]
    omega
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    dsimp only [heightReflect]
    omega

/-- Translation transports the exact `ξ` law exactly to the `t+ξ` law. -/
def translateEquiv {D : Set Lattice} (X : NonnegativeExactBoundary D)
    (t : ℤ) (ht : 0 ≤ t) (hteven : Even t) :
    SignedHom X.data ≃ SignedHom (X.translate t ht).data where
  toFun h := ⟨heightTranslate t hteven h.1, by
    apply ((X.translate t ht).signedCondition_data_iff _).mpr
    intro v hv
    have hh := X.signedCondition_data_iff h.1 |>.mp h.2 v hv
    change h.1.1 v + t = t + X.ξ v
    omega⟩
  invFun g := ⟨heightTranslate (-t) (Even.neg hteven) g.1, by
    apply (X.signedCondition_data_iff _).mpr
    intro v hv
    have hg := (X.translate t ht).signedCondition_data_iff g.1 |>.mp g.2 v hv
    change g.1.1 v + -t = X.ξ v
    dsimp only [NonnegativeExactBoundary.translate] at hg
    omega⟩
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    dsimp only [heightTranslate]
    omega
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    dsimp only [heightTranslate]
    omega

/-- Admissibility transports along reflection. -/
theorem reflectAdmissible {D : Set Lattice} [Fintype D]
    (X : NonnegativeExactBoundary D) [Admissible X.data]
    (t : ℤ) (ht : ∀ v ∈ X.B, X.ξ v ≤ t) (hteven : Even t) :
    Admissible (X.reflect t ht).data where
  finite := Finite.of_equiv _ (reflectEquiv X t ht hteven)
  nonempty := Nonempty.map (reflectEquiv X t ht hteven) inferInstance

/-- Admissibility transports along translation. -/
theorem translateAdmissible {D : Set Lattice} [Fintype D]
    (X : NonnegativeExactBoundary D) [Admissible X.data]
    (t : ℤ) (ht : 0 ≤ t) (hteven : Even t) :
    Admissible (X.translate t ht).data where
  finite := Finite.of_equiv _ (translateEquiv X t ht hteven)
  nonempty := Nonempty.map (translateEquiv X t ht hteven) inferInstance


/-- The negative crossing at level `m` is exactly the reflected positive
crossing at level `t+m`. -/
lemma negCrossing_preimage_reflect {D : Set Lattice}
    (X : NonnegativeExactBoundary D) (t : ℤ) (ht : ∀ v ∈ X.B, X.ξ v ≤ t)
    (hteven : Even t) (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    negCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m =
      (reflectEquiv X t ht hteven) ⁻¹'
        posCrossingEvent S A B r
          (fun (g : SignedHom (X.reflect t ht).data) (v : D) => g.1.1 v) (t + m) := by
  ext h
  simp only [negCrossingEvent, posCrossingEvent, Set.mem_ofPred_eq,
    Set.mem_preimage, Crossing, IsCrossingPath]
  constructor
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    refine ⟨γ, hne, hhead, hlast, ?_, hchain⟩
    intro z hz
    refine ⟨(hmem z hz).1, ?_⟩
    have hzval := (hmem z hz).2
    change t + m ≤ t - h.1.1 z
    omega
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    refine ⟨γ, hne, hhead, hlast, ?_, hchain⟩
    intro z hz
    refine ⟨(hmem z hz).1, ?_⟩
    have hzval := (hmem z hz).2
    change h.1.1 z ≤ -m
    change t + m ≤ t - h.1.1 z at hzval
    omega

/-- The positive crossing at level `m` is exactly the translated positive
crossing at level `t+m`. -/
lemma posCrossing_preimage_translate {D : Set Lattice}
    (X : NonnegativeExactBoundary D) (t : ℤ) (ht : 0 ≤ t) (hteven : Even t)
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    posCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m =
      (translateEquiv X t ht hteven) ⁻¹'
        posCrossingEvent S A B r
          (fun (g : SignedHom (X.translate t ht).data) (v : D) => g.1.1 v) (t + m) := by
  ext h
  simp only [posCrossingEvent, Set.mem_ofPred_eq, Set.mem_preimage,
    Crossing, IsCrossingPath]
  constructor
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    refine ⟨γ, hne, hhead, hlast, ?_, hchain⟩
    intro z hz
    refine ⟨(hmem z hz).1, ?_⟩
    have hzval := (hmem z hz).2
    change t + m ≤ h.1.1 z + t
    omega
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    refine ⟨γ, hne, hhead, hlast, ?_, hchain⟩
    intro z hz
    refine ⟨(hmem z hz).1, ?_⟩
    have hzval := (hmem z hz).2
    change m ≤ h.1.1 z
    change t + m ≤ h.1.1 z + t at hzval
    omega

/-- Positive crossings are increasing in the raw planar-height order. -/
lemma increasing_posCrossingEvent_planarHeight {D : Set Lattice}
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    IncreasingEvent (posCrossingEvent S A B r
      (fun (h : PlanarHeight D) (v : D) => h.1 v) m) := by
  rintro h k hhk ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  refine ⟨γ, hne, hhead, hlast, ?_, hchain⟩
  intro z hz
  exact ⟨(hmem z hz).1, (hmem z hz).2.trans (hhk z)⟩

/-- Signed CBC on the two affine boundary laws, evaluated at the same genuine
positive crossing event at level `t+m`. -/
lemma shifted_positive_crossing_probability_le {D : Set Lattice} [Fintype D]
    (X : NonnegativeExactBoundary D) (t : ℤ) (ht0 : 0 ≤ t)
    (ht : ∀ v ∈ X.B, X.ξ v ≤ t)
    [Admissible (X.reflect t ht).data] [Admissible (X.translate t ht0).data]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    (planarSignedUniformMeasure (X.reflect t ht).data).real
        (posCrossingEvent S A B r
          (fun (g : SignedHom (X.reflect t ht).data) (v : D) => g.1.1 v) (t + m)) ≤
      (planarSignedUniformMeasure (X.translate t ht0).data).real
        (posCrossingEvent S A B r
          (fun (g : SignedHom (X.translate t ht0).data) (v : D) => g.1.1 v) (t + m)) := by
  classical
  rw [planarSignedUniformMeasure_real, planarSignedUniformMeasure_real]
  have hmono : Monotone (eventIndicator (posCrossingEvent S A B r
      (fun (h : PlanarHeight D) (v : D) => h.1 v) (t + m))) :=
    monotone_eventIndicator (increasing_posCrossingEvent_planarHeight S A B r (t + m))
  exact signedHom_cbc _ _ (X.reflect_le_translate ht0 ht)
    (eventIndicator (posCrossingEvent S A B r
      (fun (h : PlanarHeight D) (v : D) => h.1 v) (t + m))) hmono

/-- Uniform counting measures transport between arbitrary equivalent finite
configuration types, retaining the two different exact boundary supports. -/
private theorem map_uniform_measure_between {α β : Type*}
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (e : α ≃ β) :
    Measure.map e (PMF.uniformOfFintype α).toMeasure =
      (PMF.uniformOfFintype β).toMeasure := by
  classical
  ext s hs
  let _ := Fintype.ofFinite s
  let _ := Fintype.ofFinite (e ⁻¹' s)
  rw [Measure.map_apply Measurable.of_discrete hs,
    PMF.toMeasure_uniformOfFintype_apply _ hs,
    PMF.toMeasure_uniformOfFintype_apply _ (hs.preimage Measurable.of_discrete)]
  have he : (e ⁻¹' s : Set α) ≃ s := e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr he, Fintype.card_congr e]


/-- **DCKMO (2.3), nonnegative exact boundary, path/crossing form.**
An absolute crossing is at
most twice as likely as the positive crossing under the same actual uniform
signed height law.  The proof uses a temporary even affine shift, which does
not occur in the statement. -/
lemma signedAbsCrossing_le_two_mul_pos_of_even_shift {D : Set Lattice} [Fintype D]
    (X : NonnegativeExactBoundary D) [Admissible X.data]
    (t : ℤ) (hteven : Even t) (ht0 : 0 ≤ t) (ht : ∀ v ∈ X.B, X.ξ v ≤ t)
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) (hm : 0 < m)
    (hstep : ∀ (h : SignedHom X.data) {u v}, r u v →
      |h.1.1 u - h.1.1 v| < 2 * m) :
    (planarSignedUniformMeasure X.data).real
        (absCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m) ≤
      2 * (planarSignedUniformMeasure X.data).real
        (posCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m) := by
  classical
  let _ := reflectAdmissible X t ht hteven
  let _ := translateAdmissible X t ht0 hteven
  let negEvent := negCrossingEvent S A B r
    (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m
  let posEvent := posCrossingEvent S A B r
    (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m
  let posReflect := posCrossingEvent S A B r
    (fun (g : SignedHom (X.reflect t ht).data) (v : D) => g.1.1 v) (t + m)
  let posTranslate := posCrossingEvent S A B r
    (fun (g : SignedHom (X.translate t ht0).data) (v : D) => g.1.1 v) (t + m)
  have hmapReflect : Measure.map (reflectEquiv X t ht hteven)
      (planarSignedUniformMeasure X.data) =
      planarSignedUniformMeasure (X.reflect t ht).data := by
    unfold planarSignedUniformMeasure
    exact map_uniform_measure_between (reflectEquiv X t ht hteven)
  have hrealReflect := congrArg
    (fun μ : Measure (SignedHom (X.reflect t ht).data) => μ.real posReflect) hmapReflect
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete] at hrealReflect
  have hneg : (planarSignedUniformMeasure X.data).real negEvent =
      (planarSignedUniformMeasure (X.reflect t ht).data).real posReflect := by
    rw [show negEvent = (reflectEquiv X t ht hteven) ⁻¹' posReflect from
      negCrossing_preimage_reflect X t ht hteven S A B r m]
    exact hrealReflect
  have hmapTranslate : Measure.map (translateEquiv X t ht0 hteven)
      (planarSignedUniformMeasure X.data) =
      planarSignedUniformMeasure (X.translate t ht0).data := by
    unfold planarSignedUniformMeasure
    exact map_uniform_measure_between (translateEquiv X t ht0 hteven)
  have hrealTranslate := congrArg
    (fun μ : Measure (SignedHom (X.translate t ht0).data) => μ.real posTranslate) hmapTranslate
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete] at hrealTranslate
  have hpos : (planarSignedUniformMeasure X.data).real posEvent =
      (planarSignedUniformMeasure (X.translate t ht0).data).real posTranslate := by
    rw [show posEvent = (translateEquiv X t ht0 hteven) ⁻¹' posTranslate from
      posCrossing_preimage_translate X t ht0 hteven S A B r m]
    exact hrealTranslate
  have hcompare := shifted_positive_crossing_probability_le X t ht0 ht S A B r m
  rw [← hpos] at hcompare
  have hnegle : (planarSignedUniformMeasure X.data).real negEvent ≤
      (planarSignedUniformMeasure X.data).real posEvent := by
    rw [hneg]
    exact hcompare
  change (planarSignedUniformMeasure X.data).real
      (absCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m) ≤ _
  rw [absCrossingEvent_eq_union S A B r
    (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m hm hstep]
  change (planarSignedUniformMeasure X.data).real (posEvent ∪ negEvent) ≤
    2 * (planarSignedUniformMeasure X.data).real posEvent
  calc
    _ ≤ (planarSignedUniformMeasure X.data).real posEvent +
        (planarSignedUniformMeasure X.data).real negEvent := measureReal_union_le _ _
    _ ≤ 2 * (planarSignedUniformMeasure X.data).real posEvent := by linarith

/-- The same factor-of-two comparison with the dominating even level chosen
from the finite exact boundary itself. -/
theorem signedAbsCrossing_measureReal_le_two_mul_pos_of_nonneg_exact
    {D : Set Lattice} [Fintype D]
    (X : NonnegativeExactBoundary D) [Admissible X.data]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) (hm : 0 < m)
    (hstep : ∀ (h : SignedHom X.data) {u v}, r u v →
      |h.1.1 u - h.1.1 v| < 2 * m) :
    (planarSignedUniformMeasure X.data).real
        (absCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m) ≤
      2 * (planarSignedUniformMeasure X.data).real
        (posCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m) := by
  obtain ⟨t, hteven, ht0, ht⟩ := X.exists_even_dominating
  exact signedAbsCrossing_le_two_mul_pos_of_even_shift X t hteven ht0 ht S A B r m hm hstep

/-- Exterior-profile form of the same inequality.  The left side is exactly
`signedAbsoluteProbability`, retaining the source's signed-component weight. -/
theorem signedAbsoluteProbability_le_two_mul_pos_of_nonneg_exact
    {D : Set Lattice} [Fintype D]
    (X : NonnegativeExactBoundary D) [Admissible X.data]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) (hm : 0 < m)
    (hstep : ∀ (h : SignedHom X.data) {u v}, r u v →
      |h.1.1 u - h.1.1 v| < 2 * m) :
    signedAbsoluteProbability X.data (profileCrossingEvent X.data S A B r m) ≤
      2 * (planarSignedUniformMeasure X.data).real
        (posCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m) := by
  rw [← planarSignedUniformMeasure_real_abs]
  exact signedAbsCrossing_measureReal_le_two_mul_pos_of_nonneg_exact X S A B r m hm hstep

/-- Ordinary adjacent-face paths satisfy the DCKMO step bound directly from
`IsPlanarHeight`, giving the high-height event form of the sign comparison. -/
theorem signedAbsAdjacentCrossing_measureReal_le_two_mul_pos_of_nonneg_exact
    {D : Set Lattice} [Fintype D]
    (X : NonnegativeExactBoundary D) [Admissible X.data]
    (S A B : Set D) (m : ℤ) (hm : 0 < m) :
    (planarSignedUniformMeasure X.data).real
        (absCrossingEvent S A B (planarGraph D).Adj
          (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m) ≤
      2 * (planarSignedUniformMeasure X.data).real
        (posCrossingEvent S A B (planarGraph D).Adj
          (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m) := by
  apply signedAbsCrossing_measureReal_le_two_mul_pos_of_nonneg_exact X S A B _ m hm
  intro h u v huv
  rw [h.1.2.1 huv]
  omega

/-- A domain on which every odd face sees an adjacent even face.  Discrete
domains generated by a nonempty set of primal vertices satisfy this property:
all faces sharing the primal corner belong to the domain. -/
def OddParityPropagating (D : Set Lattice) : Prop :=
  ∀ v : D, ¬ EvenVertex v.1 →
    ∃ w : D, EvenVertex w.1 ∧ ColoringAdjacent v.1 w.1

/-- On a parity-propagating domain, unit increments force odd values on odd
faces.  Together with `IsPlanarHeight`'s even-face condition, this is exactly
DCKMO's even-on-even/odd-on-odd height carrier. -/
theorem odd_height_value_of_oddParityPropagating {D : Set Lattice}
    (hD : OddParityPropagating D) (h : PlanarHeight D)
    (v : D) (hv : ¬ EvenVertex v.1) : Odd (h.1 v) := by
  obtain ⟨w, hw, hvw⟩ := hD v hv
  have hstep := h.2.1 hvw
  have hweven := h.2.2 w hw
  by_contra hn
  rw [Int.not_odd_iff_even] at hn
  have hdiff : Even (h.1 v - h.1 w) := Even.sub hn hweven
  rcases hdiff with ⟨d, hd⟩
  rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hstep with heq | heq <;> omega

/-- Consequently an exact admissible boundary is odd on odd faces in the same
source domains; no extra parity hypothesis is hidden in `NonnegativeExactBoundary`. -/
theorem odd_exactBoundary_of_oddParityPropagating {D : Set Lattice} [Fintype D]
    (hD : OddParityPropagating D) (X : NonnegativeExactBoundary D) [Admissible X.data]
    (v : D) (hv : v ∈ X.B) (hvo : ¬ EvenVertex v.1) : Odd (X.ξ v) := by
  let h : SignedHom X.data := Classical.choice inferInstance
  have hh := (X.signedCondition_data_iff h.1).mp h.2 v hv
  rw [← hh]
  exact odd_height_value_of_oddParityPropagating hD h.1 v hvo

/-- The componentwise least admissible signed height, constructed as the meet
of the entire nonempty finite support. -/
noncomputable def signedHomMinimum {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] : SignedHom C :=
  Finset.inf' Finset.univ Finset.univ_nonempty id

lemma signedHomMinimum_le {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (h : SignedHom C) :
    signedHomMinimum C ≤ h :=
  Finset.inf'_le id (Finset.mem_univ h)

@[simp] lemma signedHomMinimum_apply_le {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (h : SignedHom C) (v : D) :
    (signedHomMinimum C).1.1 v ≤ h.1.1 v :=
  signedHomMinimum_le C h v

/-- Characterization of the least extension: minimality is equivalent to being
below every admissible signed height. -/
theorem eq_signedHomMinimum_iff {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (h : SignedHom C) :
    h = signedHomMinimum C ↔ ∀ k : SignedHom C, h ≤ k := by
  constructor
  · intro hh k
    rw [hh]
    exact signedHomMinimum_le C k
  · intro hh
    exact le_antisymm (hh (signedHomMinimum C)) (signedHomMinimum_le C h)

/-- The least extension still has exactly the prescribed boundary values. -/
lemma signedHomMinimum_exact_boundary {D : Set Lattice} [Fintype D]
    (X : NonnegativeExactBoundary D) [Admissible X.data]
    (v : D) (hv : v ∈ X.B) :
    (signedHomMinimum X.data).1.1 v = X.ξ v :=
  X.signedCondition_data_iff _ |>.mp (signedHomMinimum X.data).2 v hv

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
