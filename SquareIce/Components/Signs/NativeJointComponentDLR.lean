import SquareIce.Components.Signs.NativeBoundedComponentDLR

/-!
# Joint coherent component signs from individual bounded flips

Finite-word flip transport on a general measure, and its native square-ice
specialization.  No independence of the geometry is assumed.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

open CoherentE3 CoherentConsumer E3Integrity NativeBoundedComponentDLR

noncomputable section

/-! ## Equal fibres of a finite surjective group homomorphism -/

/-- Translation identifies any two fibres of a surjective finite group
homomorphism. -/
@[to_additive]
noncomputable def groupFiberEquiv {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hφ : Function.Surjective φ) (y z : H) :
    {x : G // φ x = y} ≃ {x : G // φ x = z} :=
  let a := Classical.choose (hφ (z * y⁻¹))
  have ha : φ a = z * y⁻¹ := Classical.choose_spec (hφ (z * y⁻¹))
  { toFun := fun x => ⟨a * x.1, by
      rw [map_mul, ha, x.2]
      group⟩
    invFun := fun x => ⟨a⁻¹ * x.1, by
      rw [map_mul, map_inv, ha, x.2]
      group⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp) }

@[to_additive]
lemma card_groupFiber_eq {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (φ : G →* H) (hφ : Function.Surjective φ)
    (y z : H) :
    Fintype.card {x : G // φ x = y} = Fintype.card {x : G // φ x = z} :=
  Fintype.card_congr (groupFiberEquiv φ hφ y z)

/-- A surjective homomorphism of finite groups preserves normalized
expectations, without requiring its kernel to be constructed explicitly. -/
@[to_additive expect_comp_surjective_addMonoidHom]
theorem expect_comp_surjective_groupHom {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H]
    (φ : G →* H) (hφ : Function.Surjective φ) (f : H → ℝ) :
    (𝔼 x : G, f (φ x)) = 𝔼 y : H, f y := by
  classical
  let k := Fintype.card {x : G // φ x = 1}
  have hfiber (y : H) : Fintype.card {x : G // φ x = y} = k :=
    card_groupFiber_eq φ hφ y 1
  have hfiber_sum (y : H) :
      (∑ x : {x : G // φ x = y}, f (φ x)) = (k : ℝ) * f y := by
    calc
      _ = ∑ _x : {x : G // φ x = y}, f y := by
        apply Finset.sum_congr rfl
        intro x _hx
        rw [x.2]
      _ = (k : ℝ) * f y := by simp [k, hfiber y]
  have hsum : (∑ x : G, f (φ x)) = (k : ℝ) * ∑ y : H, f y := by
    calc
      _ = ∑ y : H, ∑ x : {x : G // φ x = y}, f (φ x) :=
        (Fintype.sum_fiberwise φ (fun x => f (φ x))).symm
      _ = ∑ y : H, (k : ℝ) * f y := by
        apply Finset.sum_congr rfl
        intro y _hy
        exact hfiber_sum y
      _ = (k : ℝ) * ∑ y : H, f y := by rw [Finset.mul_sum]
  have hcard : Fintype.card G = Fintype.card H * k := by
    have hc := Fintype.sum_fiberwise (M := ℕ) φ (fun _x : G => 1)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hc
    calc
      Fintype.card G = ∑ y : H, Fintype.card {x : G // φ x = y} := hc.symm
      _ = ∑ _y : H, k := by
        apply Finset.sum_congr rfl
        intro y _hy
        exact hfiber y
      _ = Fintype.card H * k := by simp
  have hk : k ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨⟨1, map_one φ⟩⟩)
  have hH : Fintype.card H ≠ 0 := Nat.ne_of_gt Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    hsum, hcard, Nat.cast_mul]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hHR : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH
  field_simp

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open CoherentE3 CoherentConsumer E3Integrity NativeBoundedComponentDLR

noncomputable section

/-- Uniform averaging over words followed by an additive sign translation
reduces to the uniform fair-sign average. -/
theorem expect_add_comp_surjective {G H : Type*}
    [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (φ : G →+ H) (hφ : Function.Surjective φ) (f : H → ℝ) (s : H) :
    (𝔼 g : G, f (φ g + s)) = 𝔼 ε : H, f ε := by
  classical
  calc
    _ = 𝔼 z : H, f (z + s) :=
      expect_comp_surjective_addMonoidHom φ hφ (fun z => f (z + s))
    _ = _ := Fintype.expect_equiv (Equiv.addRight s) (fun z => f (z + s)) f
      (fun _ => rfl)

/-- Integration commutes with a finite normalized expectation when every
fiber is integrable. -/
theorem integral_expect {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    (∫ ω, (𝔼 i : ι, f i ω) ∂μ) = 𝔼 i : ι, ∫ ω, f i ω ∂μ := by
  classical
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [integral_div]
  congr 1
  rw [integral_finsetSum]
  intro i _hi
  exact hf i

/-- A finite family of integrable real functions has integrable normalized
expectation. -/
theorem integrable_expect {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω => 𝔼 i : ι, f i ω) μ := by
  classical
  simp_rw [Fintype.expect_eq_sum_div_card]
  apply Integrable.div_const
  exact integrable_finsetSum _ (fun i _hi => hf i)

/-- **Measure-valued finite flip transport.**  If each word is
measure-preserving, the sign is toggled by a surjective finite-group quotient,
and the coefficient is word-invariant, then the actual and fair expectations
have the same integral.  Fair-side integrability is derived, not presupposed. -/
theorem integrable_fair_and_integral_of_surjective_wordAction
    {G H Ω : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (T : G → Ω ≃ᵐ Ω) (φ : G →+ H) (hφ : Function.Surjective φ)
    (sign : Ω → H) (F : Ω → H → ℝ)
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (hsign : ∀ g ω, sign (T g ω) = φ g + sign ω)
    (hF : ∀ g ω ε, F (T g ω) ε = F ω ε)
    (hactual : Integrable (fun ω => F ω (sign ω)) μ) :
    Integrable (fun ω => 𝔼 ε : H, F ω ε) μ ∧
      (∫ ω, F ω (sign ω) ∂μ) = ∫ ω, (𝔼 ε : H, F ω ε) ∂μ := by
  classical
  let f : G → Ω → ℝ := fun g ω => F ω (φ g + sign ω)
  have htrans (g : G) :
      (fun ω => F (T g ω) (sign (T g ω))) = f g := by
    funext ω
    rw [hsign, hF]
  have hf (g : G) : Integrable (f g) μ := by
    rw [← htrans g]
    exact (hT g).integrable_comp_emb (T g).measurableEmbedding |>.mpr hactual
  have havg : (fun ω => 𝔼 g : G, f g ω) =
      (fun ω => 𝔼 ε : H, F ω ε) := by
    funext ω
    exact expect_add_comp_surjective φ hφ (F ω) (sign ω)
  have hfair : Integrable (fun ω => 𝔼 ε : H, F ω ε) μ := by
    rw [← havg]
    exact integrable_expect f hf
  refine ⟨hfair, ?_⟩
  calc
    (∫ ω, F ω (sign ω) ∂μ) = 𝔼 _g : G, ∫ ω, F ω (sign ω) ∂μ := by simp
    _ = 𝔼 g : G, ∫ ω, F (T g ω) (sign (T g ω)) ∂μ := by
      apply Finset.expect_congr rfl
      intro g _hg
      exact ((hT g).integral_comp' (f := T g)
        (fun ω => F ω (sign ω))).symm
    _ = 𝔼 g : G, ∫ ω, f g ω ∂μ := by
      apply Finset.expect_congr rfl
      intro g _hg
      rw [htrans]
    _ = ∫ ω, (𝔼 g : G, f g ω) ∂μ := (integral_expect μ f hf).symm
    _ = ∫ ω, (𝔼 ε : H, F ω ε) ∂μ := by rw [havg]

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open CoherentE3 CoherentConsumer E3Integrity NativeBoundedComponentDLR

noncomputable section

/-- The measurable native one-seed equivalence, using only the explicitly
supplied invariance of that seed flip. -/
noncomputable def nativeSeedEquiv {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (i : OddFaceIndex) : Environment ≃ᵐ Environment :=
  MeasurableEquiv.ofInvolutive (boundedComponentFlip i.1 i.2)
    (boundedComponentFlip_boundedComponentFlip i.1 i.2) (hflip i).measurable

@[simp] lemma nativeSeedEquiv_apply {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (i : OddFaceIndex) (ω : Environment) :
    nativeSeedEquiv hflip i ω = boundedComponentFlip i.1 i.2 ω := rfl

/-- A fixed word of native bounded flips.  Duplicate marks are intentionally
not removed: two flips of one physical component cancel. -/
noncomputable def nativeWordEquiv {s : Finset OddFaceIndex} {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (b : s → Bool) : List s → Environment ≃ᵐ Environment
  | [] => MeasurableEquiv.refl _
  | a :: l => (nativeWordEquiv hflip b l).trans
      (if b a then nativeSeedEquiv hflip a else MeasurableEquiv.refl _)

@[simp] lemma nativeWordEquiv_nil {s : Finset OddFaceIndex} {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (b : s → Bool) (ω : Environment) :
    nativeWordEquiv hflip b [] ω = ω := rfl

@[simp] lemma nativeWordEquiv_cons {s : Finset OddFaceIndex} {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (b : s → Bool) (a : s) (l : List s) (ω : Environment) :
    nativeWordEquiv hflip b (a :: l) ω =
      (if b a then nativeSeedEquiv hflip a else MeasurableEquiv.refl _)
        (nativeWordEquiv hflip b l ω) := rfl

lemma measurePreserving_nativeWordEquiv {s : Finset OddFaceIndex}
    {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (b : s → Bool) (l : List s) :
    MeasurePreserving (nativeWordEquiv hflip b l) μ μ := by
  induction l with
  | nil =>
      change MeasurePreserving (fun ω : Environment => nativeWordEquiv hflip b [] ω) μ μ
      simp only [nativeWordEquiv_nil]
      exact ⟨measurable_id, Measure.map_id⟩
  | cons a l ih =>
      change MeasurePreserving (fun ω => nativeWordEquiv hflip b (a :: l) ω) μ μ
      by_cases hb : b a
      · simp only [nativeWordEquiv_cons, hb, if_true, nativeSeedEquiv_apply]
        exact (hflip a).comp ih
      · simp only [nativeWordEquiv_cons, hb]
        exact ih

lemma selectedField_nativeWordEquiv {s : Finset OddFaceIndex} {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (b : s → Bool) (l : List s) (ω : Environment) :
    selectedField (nativeWordEquiv hflip b l ω) = selectedField ω := by
  induction l generalizing ω with
  | nil => rfl
  | cons a l ih =>
      by_cases hb : b a
      · rw [nativeWordEquiv_cons, if_pos hb, nativeSeedEquiv_apply,
          selectedField_boundedComponentFlip, ih]
      · rw [nativeWordEquiv_cons, if_neg hb, MeasurableEquiv.refl_apply, ih]

lemma goodSeeds_nativeWordEquiv_iff {s : Finset OddFaceIndex} {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (b : s → Bool) (l : List s) (ω : Environment) :
    GoodSeeds s (nativeWordEquiv hflip b l ω) ↔ GoodSeeds s ω :=
  goodSeeds_iff_of_selectedField_eq (selectedField_nativeWordEquiv hflip b l ω) s

/-- Equal complementary components have the same finite odd-face mark set,
independently of the chosen representative and finiteness witnesses. -/
lemma componentSeeds_eq_of_complementComponent_eq_of_good
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (i j : s)
    (hc : complementComponent (normalizedHeight ω) i.1.1 =
      complementComponent (normalizedHeight ω) j.1.1) :
    SaturatedActualPhase.componentSeeds i.1.2 (hgood i.1 i.2) =
      SaturatedActualPhase.componentSeeds j.1.2 (hgood j.1 j.2) := by
  ext k
  exact (SaturatedActualPhase.mem_componentSeeds i.1.2 (hgood i.1 i.2) k).trans
    (by rw [hc]; exact
      (SaturatedActualPhase.mem_componentSeeds j.1.2 (hgood j.1 j.2) k).symm)

/-- Two marked representatives have the same physical-component index exactly
when their underlying complementary components coincide. -/
lemma componentIndex_eq_iff_complementComponent_eq_of_good
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (i j : s) :
    componentIndex hgood i = componentIndex hgood j ↔
      complementComponent (normalizedHeight ω) i.1.1 =
        complementComponent (normalizedHeight ω) j.1.1 := by
  constructor
  · intro hij
    have hc : physicalComponent hgood i = physicalComponent hgood j :=
      congrArg Subtype.val hij
    have hown : j.1 ∈ physicalComponent hgood j :=
      (SaturatedActualPhase.mem_componentSeeds j.1.2 (hgood j.1 j.2) j.1).mpr
        (seed_mem_complementComponent _ _)
    rw [← hc] at hown
    have hmem : j.1.1 ∈ complementComponent (normalizedHeight ω) i.1.1 :=
      (SaturatedActualPhase.mem_componentSeeds i.1.2 (hgood i.1 i.2) j.1).mp hown
    exact (SaturatedActualPhase.complementComponent_eq_of_mem hmem).symm
  · intro hc
    apply Subtype.ext
    exact componentSeeds_eq_of_complementComponent_eq_of_good hgood i j hc

/-- One native flip toggles exactly the marked signs in its component. -/
theorem nativeOddSign_boundedComponentFlip_of_good
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (a i : s) :
    nativeOddSign i.1 (boundedComponentFlip a.1.1 a.1.2 ω) =
      nativeOddSign i.1 ω +
        if complementComponent (normalizedHeight ω) a.1.1 =
            complementComponent (normalizedHeight ω) i.1.1 then true else false := by
  by_cases hai : complementComponent (normalizedHeight ω) a.1.1 =
      complementComponent (normalizedHeight ω) i.1.1
  · have hi : i.1.1 ∈ complementComponent (normalizedHeight ω) a.1.1 := by
      rw [hai]
      exact seed_mem_complementComponent _ _
    unfold nativeOddSign
    rw [normalizedHeight_boundedComponentFlip_of_finite a.1.1 a.1.2 ω
        (hgood a.1 a.2),
      oddSpin_componentFlip_of_mem (normalizedHeight_zero ω)
        (normalizedHeight_oneLipschitz ω) a.1.2 (hgood a.1 a.2) hi,
      HeightEnsemble.spinBool_neg (oddSpin_eq_or (normalizedHeight ω) i.1.1)]
    simp [hai, Bool.add_eq_xor]
  · have hi : i.1.1 ∉ complementComponent (normalizedHeight ω) a.1.1 := by
      intro hmem
      exact hai (SaturatedActualPhase.complementComponent_eq_of_mem hmem).symm
    unfold nativeOddSign
    rw [normalizedHeight_boundedComponentFlip_of_finite a.1.1 a.1.2 ω
        (hgood a.1 a.2),
      oddSpin_componentFlip_of_not_mem (normalizedHeight_zero ω)
        (normalizedHeight_oneLipschitz ω) a.1.2 (hgood a.1 a.2) hi]
    simp only [if_neg hai]
    change _ = _ + (0 : Bool)
    exact (add_zero _).symm

/-- The Boolean parity contributed by all selected marks of a word at one
marked face. -/
def markedParity {s : Finset OddFaceIndex} (ω : Environment)
    (b : s → Bool) (l : List s) (i : s) : Bool :=
  (l.map fun a => if b a ∧
      complementComponent (normalizedHeight ω) a.1.1 =
        complementComponent (normalizedHeight ω) i.1.1 then true else false).sum

/-- The marked sign after a word is the original sign plus the literal word
parity. -/
theorem nativeOddSign_nativeWordEquiv {s : Finset OddFaceIndex}
    {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (b : s → Bool) (l : List s) {ω : Environment} (hgood : GoodSeeds s ω)
    (i : s) :
    nativeOddSign i.1 (nativeWordEquiv hflip b l ω) =
      nativeOddSign i.1 ω + markedParity ω b l i := by
  induction l generalizing ω with
  | nil => simp [markedParity]
  | cons a l ih =>
      let η := nativeWordEquiv hflip b l ω
      have hgeom : selectedField η = selectedField ω :=
        selectedField_nativeWordEquiv hflip b l ω
      have hgoodη : GoodSeeds s η := (goodSeeds_nativeWordEquiv_iff hflip b l ω).mpr hgood
      have hca : complementComponent (normalizedHeight η) a.1.1 =
          complementComponent (normalizedHeight ω) a.1.1 :=
        complementComponent_eq_of_selectedField_eq hgeom a.1.1
      have hci : complementComponent (normalizedHeight η) i.1.1 =
          complementComponent (normalizedHeight ω) i.1.1 :=
        complementComponent_eq_of_selectedField_eq hgeom i.1.1
      by_cases hb : b a
      · rw [nativeWordEquiv_cons, if_pos hb, nativeSeedEquiv_apply,
          nativeOddSign_boundedComponentFlip_of_good hgoodη]
        rw [ih hgood, hca, hci]
        simp only [markedParity, List.map_cons, List.sum_cons, hb, true_and]
        change nativeOddSign i.1 ω + markedParity ω b l i +
          (if complementComponent (normalizedHeight ω) a.1.1 =
            complementComponent (normalizedHeight ω) i.1.1 then true else false) = _
        unfold markedParity
        abel
      · rw [nativeWordEquiv_cons, if_neg hb, MeasurableEquiv.refl_apply, ih hgood]
        simp [markedParity, hb]
        rfl

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open CoherentE3 CoherentConsumer E3Integrity NativeBoundedComponentDLR

noncomputable section

/-- Boolean word bits mapped to physical-component parities. -/
noncomputable def componentParity {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) : (s → Bool) →+ (physicalComponents s hgood → Bool) where
  toFun b c := ∑ a : s, if componentIndex hgood a = c then b a else false
  map_zero' := by
    funext c
    simp only [Pi.zero_apply, Bool.zero_eq_false]
    simp [← Bool.zero_eq_false]
  map_add' := by
    intro b d
    funext c
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _ha
    by_cases hac : componentIndex hgood a = c
    · simp only [if_pos hac]
    · simp only [if_neg hac]
      rfl

@[simp] lemma componentParity_apply {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (b : s → Bool) (c : physicalComponents s hgood) :
    componentParity hgood b c =
      ∑ a : s, if componentIndex hgood a = c then b a else false := rfl

/-- On the complete list of marks, the literal native-word parity is exactly
the grouped physical-component parity. -/
lemma markedParity_univ_eq_componentParity {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) (b : s → Bool) (i : s) :
    markedParity ω b (Finset.univ : Finset s).toList i =
      componentParity hgood b (componentIndex hgood i) := by
  let f : s → Bool := fun a => if b a ∧
      complementComponent (normalizedHeight ω) a.1.1 =
        complementComponent (normalizedHeight ω) i.1.1 then true else false
  have hlist := List.sum_toFinset f (Finset.univ : Finset s).nodup_toList
  rw [Finset.toList_toFinset] at hlist
  change (List.map f (Finset.univ : Finset s).toList).sum = _
  rw [← hlist]
  unfold componentParity
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hai : componentIndex hgood a = componentIndex hgood i
  · have hc := (componentIndex_eq_iff_complementComponent_eq_of_good hgood a i).mp hai
    simp [f, hai, hc]
  · have hc : ¬complementComponent (normalizedHeight ω) a.1.1 =
        complementComponent (normalizedHeight ω) i.1.1 :=
      fun hc => hai ((componentIndex_eq_iff_complementComponent_eq_of_good hgood a i).mpr hc)
    simp [f, hai, hc]

/-- Every physical-component sign vector is realized by word bits.  Duplicate
marks make no independent contribution: only the selected representative of a
component is switched on in the explicit preimage. -/
theorem surjective_componentParity {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) :
    Function.Surjective (componentParity hgood) := by
  intro ε
  let r := componentRepresentative hgood
  have hr (c : physicalComponents s hgood) : componentIndex hgood (r c) = c := by
    apply Subtype.ext
    exact physicalComponent_componentRepresentative hgood c
  let b : s → Bool := fun a =>
    if ∃ c, r c = a then ε (componentIndex hgood a) else false
  refine ⟨b, ?_⟩
  funext c
  rw [componentParity_apply]
  rw [Finset.sum_eq_single (r c)]
  · rw [if_pos (hr c)]
    unfold b
    rw [if_pos ⟨c, rfl⟩, hr c]
  · intro a _ha har
    by_cases hac : componentIndex hgood a = c
    · by_cases hex : ∃ d, r d = a
      · obtain ⟨d, rfl⟩ := hex
        have hdc : d = c := (hr d).symm.trans hac
        subst d
        exact (har rfl).elim
      · rw [if_pos hac]
        change b a = false
        unfold b
        rw [if_neg hex]
    · rw [if_neg hac]
      rfl
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open CoherentE3 CoherentConsumer E3Integrity NativeBoundedComponentDLR

noncomputable section

/-- Transporting the actual component signs back along a complete native word
adds precisely the grouped component parity. -/
theorem transportSigns_actual_nativeWordEquiv {s : Finset OddFaceIndex}
    {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (b : s → Bool) {ω : Environment} (hgood : GoodSeeds s ω)
    (hword : GoodSeeds s (nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω))
    (hgeom : selectedField
      (nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω) = selectedField ω) :
    transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hword hgood)
        (actualComponentSigns hword) =
      componentParity hgood b + actualComponentSigns hgood := by
  funext c
  let i : s := componentRepresentative hgood c
  have hci : componentIndex hgood i = c := by
    apply Subtype.ext
    exact physicalComponent_componentRepresentative hgood c
  have ht := transportSigns_componentIndex hgeom hword hgood
    (actualComponentSigns hword) i
  rw [hci] at ht
  calc
    _ = actualComponentSigns hword (componentIndex hword i) := ht
    _ = nativeOddSign i.1
        (nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω) :=
      PinnedE3.actualComponentSigns_componentIndex_bool hword i
    _ = nativeOddSign i.1 ω +
        markedParity ω b (Finset.univ : Finset s).toList i :=
      nativeOddSign_nativeWordEquiv hflip b _ hgood i
    _ = actualComponentSigns hgood (componentIndex hgood i) +
        componentParity hgood b (componentIndex hgood i) := by
      rw [markedParity_univ_eq_componentParity hgood b i]
      apply congrArg (fun z : Bool =>
        z + componentParity hgood b (componentIndex hgood i))
      exact (PinnedE3.actualComponentSigns_componentIndex_bool hgood i).symm
    _ = (componentParity hgood b + actualComponentSigns hgood) c := by
      rw [hci]
      exact (add_comm _ _).symm

/-- Coherent observables therefore have an explicit value after a complete
word, in the original varying component coordinates. -/
theorem selectedSignObservable_apply_nativeWordEquiv {s : Finset OddFaceIndex}
    {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (b : s → Bool) {ω : Environment} (hgood : GoodSeeds s ω)
    {K : ℝ} (F : SelectedSignObservable s K)
    (hword : GoodSeeds s (nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω))
    (hgeom : selectedField
      (nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω) = selectedField ω) :
    F.apply hword (actualComponentSigns hword) =
      F.apply hgood (componentParity hgood b + actualComponentSigns hgood) := by
  calc
    _ = F.apply hgood
        (transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hword hgood)
          (actualComponentSigns hword)) := F.coherent hword hgood hgeom _
    _ = _ := congrArg (F.apply hgood)
      (transportSigns_actual_nativeWordEquiv hflip b hgood hword hgeom)

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open CoherentE3 CoherentConsumer E3Integrity NativeBoundedComponentDLR

noncomputable section

/-- Literal actual side of the repaired coherent E3 clause. -/
def actualSelectedSignObservable {s : Finset OddFaceIndex} {K : ℝ}
    (F : SelectedSignObservable s K) (ω : Environment) : ℝ :=
  if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0

/-- Literal fair side of the repaired coherent E3 clause. -/
noncomputable def fairSelectedSignObservable {s : Finset OddFaceIndex} {K : ℝ}
    (F : SelectedSignObservable s K) (ω : Environment) : ℝ :=
  if h : GoodSeeds s ω then
    (𝔼 ε : physicalComponents s h → Bool, F.apply h ε) else 0

lemma actualSelectedSignObservable_nativeWord {s : Finset OddFaceIndex}
    {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    (b : s → Bool) {ω : Environment}
    {K : ℝ} (F : SelectedSignObservable s K) :
    actualSelectedSignObservable F
        (nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω) =
      if h : GoodSeeds s ω then
        F.apply h (componentParity h b + actualComponentSigns h) else 0 := by
  let η := nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω
  have hgeom : selectedField η = selectedField ω :=
    selectedField_nativeWordEquiv hflip b _ ω
  by_cases hgood : GoodSeeds s ω
  · have hword : GoodSeeds s η := (goodSeeds_nativeWordEquiv_iff hflip b _ ω).mpr hgood
    rw [actualSelectedSignObservable, dif_pos hword, dif_pos hgood]
    exact selectedSignObservable_apply_nativeWordEquiv hflip b hgood F hword hgeom
  · have hword : ¬GoodSeeds s η := by
      rw [goodSeeds_nativeWordEquiv_iff hflip b _ ω]
      exact hgood
    rw [actualSelectedSignObservable, dif_neg hgood]
    exact dif_neg hword

/-- Pointwise joint Fubini identity on the actual physical flip orbit. -/
theorem expect_actualSelectedSignObservable_nativeWord {s : Finset OddFaceIndex}
    {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    {ω : Environment} {K : ℝ} (F : SelectedSignObservable s K) :
    (𝔼 b : s → Bool, actualSelectedSignObservable F
        (nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω)) =
      fairSelectedSignObservable F ω := by
  by_cases hgood : GoodSeeds s ω
  · rw [fairSelectedSignObservable, dif_pos hgood]
    calc
      _ = 𝔼 b : s → Bool,
          F.apply hgood (componentParity hgood b + actualComponentSigns hgood) := by
        apply Finset.expect_congr rfl
        intro b _hb
        exact actualSelectedSignObservable_nativeWord hflip b F |>.trans
          (dif_pos hgood)
      _ = _ := expect_add_comp_surjective (componentParity hgood)
        (surjective_componentParity hgood) (F.apply hgood) (actualComponentSigns hgood)
  · have hword (b : s → Bool) :
        ¬GoodSeeds s (nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω) := by
      rw [goodSeeds_nativeWordEquiv_iff hflip b _ ω]
      exact hgood
    rw [fairSelectedSignObservable, dif_neg hgood]
    apply Finset.expect_eq_zero
    intro b _hb
    unfold actualSelectedSignObservable
    exact dif_neg (hword b)

lemma expect_indicator_actualSelectedSignObservable_nativeWord {s : Finset OddFaceIndex}
    {μ : Measure Environment}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) μ μ)
    {ω : Environment} {K : ℝ} (F : SelectedSignObservable s K)
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A) :
    (𝔼 b : s → Bool, A.indicator (actualSelectedSignObservable F)
        (nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω)) =
      A.indicator (fairSelectedSignObservable F) ω := by
  by_cases hωA : ω ∈ A
  · have hmem (b : s → Bool) :
        nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω ∈ A :=
      (mem_of_selectedField_eq hA (selectedField_nativeWordEquiv hflip b _ ω)).mpr hωA
    simp only [Set.indicator_of_mem hωA, Set.indicator_of_mem (hmem _)]
    exact expect_actualSelectedSignObservable_nativeWord hflip F
  · have hmem (b : s → Bool) :
        nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω ∉ A := by
      rw [mem_of_selectedField_eq hA (selectedField_nativeWordEquiv hflip b _ ω)]
      exact hωA
    rw [Set.indicator_of_notMem hωA]
    apply Finset.expect_eq_zero
    intro b _hb
    exact Set.indicator_of_notMem (hmem b) (actualSelectedSignObservable F)

/-- **Full finite-cylinder coherent E3 from individual native flips.**  All
per-seed invariances are taken on one and the same measure.  No independence
of geometries, independent marks, finite-range stream, or common-AE
boundedness is assumed.  Complete marked words generate exactly the fair law
on every varying component partition, including duplicate marks. -/
theorem fair_sign_observable_of_all_native_flips {D : StationaryModel}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) D.π D.π)
    (s : Finset OddFaceIndex) (K : ℝ) (F : SelectedSignObservable s K)
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (hactual : Integrable (actualSelectedSignObservable F) (D.π.restrict A)) :
    Integrable (fairSelectedSignObservable F) (D.π.restrict A) ∧
      (∫ ω in A, actualSelectedSignObservable F ω ∂D.π) =
        ∫ ω in A, fairSelectedSignObservable F ω ∂D.π := by
  classical
  let f : (s → Bool) → Environment → ℝ := fun b ω =>
    A.indicator (actualSelectedSignObservable F)
      (nativeWordEquiv hflip b (Finset.univ : Finset s).toList ω)
  have hAamb : MeasurableSet A := selectedGeometrySigma_le A hA
  have hbase : Integrable (A.indicator (actualSelectedSignObservable F)) D.π :=
    (integrable_indicator_iff hAamb).mpr hactual
  have hf (b : s → Bool) : Integrable (f b) D.π := by
    exact (measurePreserving_nativeWordEquiv hflip b
      (Finset.univ : Finset s).toList).integrable_comp_emb
        (nativeWordEquiv hflip b (Finset.univ : Finset s).toList).measurableEmbedding |>.mpr hbase
  have havg : (fun ω => 𝔼 b : s → Bool, f b ω) =
      A.indicator (fairSelectedSignObservable F) := by
    funext ω
    exact expect_indicator_actualSelectedSignObservable_nativeWord hflip F hA
  have hfair : Integrable (A.indicator (fairSelectedSignObservable F)) D.π := by
    rw [← havg]
    exact integrable_expect f hf
  refine ⟨(integrable_indicator_iff hAamb).mp hfair, ?_⟩
  rw [← integral_indicator hAamb, ← integral_indicator hAamb]
  calc
    (∫ ω, A.indicator (actualSelectedSignObservable F) ω ∂D.π) =
        𝔼 _b : s → Bool, ∫ ω, A.indicator (actualSelectedSignObservable F) ω ∂D.π := by
      simp
    _ = 𝔼 b : s → Bool, ∫ ω, f b ω ∂D.π := by
      apply Finset.expect_congr rfl
      intro b _hb
      exact ((measurePreserving_nativeWordEquiv hflip b
        (Finset.univ : Finset s).toList).integral_comp'
          (f := nativeWordEquiv hflip b (Finset.univ : Finset s).toList)
          (A.indicator (actualSelectedSignObservable F))).symm
    _ = ∫ ω, (𝔼 b : s → Bool, f b ω) ∂D.π := (integral_expect D.π f hf).symm
    _ = ∫ ω, A.indicator (fairSelectedSignObservable F) ω ∂D.π := by rw [havg]

/-- The exact previously open `CoherentE3Input` field, discharged only by
explicit per-seed flip invariances of the intended measure. -/
theorem coherentE3Input_of_all_native_flips (D : StationaryModel)
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) D.π D.π) :
    CoherentE3Input D where
  fair_sign_observable s K F _A hA hactual :=
    (fair_sign_observable_of_all_native_flips hflip s K F hA hactual).2

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR
