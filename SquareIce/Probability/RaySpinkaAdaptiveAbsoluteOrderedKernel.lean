import SquareIce.Probability.RaySpinkaPlanarFKG
import SquareIce.Probability.RaySpinkaHistoryTwoStepSuccess

set_option warningAsError true

/-!
# Adaptive ordered absolute-height kernels

The ordered absolute-value coupling is lifted to the two actual uniform signed
height laws.  On every ordered absolute pair, signs are sampled uniformly on
the two literal signed fibres.  The construction is then mixed over a Step-1
revelation law.  Domination is asserted only on the resulting joint support.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.AdaptiveAbsoluteOrdered

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HistoryTwoStepSuccess

noncomputable section

local instance adaptiveAbsoluteOrderedPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The uniform law on the literal nonempty fibre of `f` over `b`, regarded as
a law on the ambient finite type. -/
noncomputable def uniformFiberPMF {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) [∀ b, Nonempty {a // f a = b}] (b : β) : PMF α :=
  (PMF.uniformOfFintype {a // f a = b}).map Subtype.val

/-- Point mass of the ambient uniform-fibre kernel. -/
theorem uniformFiberPMF_apply {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) [∀ b, Nonempty {a // f a = b}] (b : β) (a : α) :
    uniformFiberPMF f b a =
      if f a = b then (Fintype.card {x // f x = b} : ℝ≥0∞)⁻¹ else 0 := by
  classical
  by_cases ha : f a = b
  · subst b
    rw [uniformFiberPMF, PMF.map_apply, tsum_eq_single ⟨a, rfl⟩]
    · simp [PMF.uniformOfFintype_apply]
    · intro c hc
      have hne : a ≠ c.1 := by
        intro hac
        apply hc
        apply Subtype.ext
        exact hac.symm
      simp [hne]
  · rw [uniformFiberPMF, PMF.map_apply]
    simp only [if_neg ha, ENNReal.tsum_eq_zero]
    intro c
    have hne : a ≠ c.1 := by
      intro hac
      apply ha
      rw [hac]
      exact c.2
    simp [hne]

/-- Mixing uniform fibre laws against the exact absolute-fibre weights of a
finite uniform law reconstructs that uniform law. -/
theorem bind_uniformFiberPMF {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] (f : α → β) [∀ b, Nonempty {a // f a = b}] (μ : PMF β)
    (hμ : ∀ a : α, μ (f a) =
      (Fintype.card {x // f x = f a} : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)) :
    μ.bind (uniformFiberPMF f) = PMF.uniformOfFintype α := by
  classical
  apply PMF.ext
  intro a
  rw [PMF.bind_apply, tsum_eq_single (f a), uniformFiberPMF_apply, if_pos rfl,
    hμ, PMF.uniformOfFintype_apply, div_eq_mul_inv, mul_assoc]
  · calc
      _ = ((Fintype.card {x // f x = f a} : ℝ≥0∞) *
          (Fintype.card {x // f x = f a} : ℝ≥0∞)⁻¹) *
            (Fintype.card α : ℝ≥0∞)⁻¹ := by ring
      _ = _ := by
        rw [ENNReal.mul_inv_cancel]
        · exact one_mul _
        · exact_mod_cast (Fintype.card_ne_zero : Fintype.card {x // f x = f a} ≠ 0)
        · exact ENNReal.natCast_ne_top _
  · intro b hb
    have hba : f a ≠ b := Ne.symm hb
    simp [uniformFiberPMF_apply, hba]

end

section Planar

variable {D : Set Lattice} [Fintype D]

noncomputable local instance planarOrderedPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance crossLeftStateNonempty (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] :
    Nonempty (TorusLimit.SupportedFiniteLaw.State (crossLeftLaw C C')) :=
  ⟨absoluteHomToCrossLeft C C' (absoluteHomMinimum C)⟩

local instance crossRightStateNonempty (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] :
    Nonempty (TorusLimit.SupportedFiniteLaw.State (crossRightLaw C C')) :=
  ⟨absoluteHomToCrossRight C C' (absoluteHomMaximum C')⟩

/-- Embed a compatible low profile in the common FKG carrier. -/
def crossLeftOfAbsolute (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (x : AbsoluteHom C) : CrossProfiles C C' :=
  (absoluteHomToCrossLeft C C' x).1

/-- Embed a compatible high profile in the common FKG carrier. -/
def crossRightOfAbsolute (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (x : AbsoluteHom C') : CrossProfiles C C' :=
  (absoluteHomToCrossRight C C' x).1

/-- Project a common-carrier profile to the low side.  Invalid profiles have
zero raw mass; the default is therefore invisible in every supported law. -/
noncomputable def absoluteOfCrossLeft (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (x : CrossProfiles C C') : AbsoluteHom C := by
  classical
  exact if hx : AbsoluteCondition C x.1 then ⟨x.1, hx⟩ else
    Classical.choice (absoluteNonemptyOfAdmissible C)

/-- Project a common-carrier profile to the high side. -/
noncomputable def absoluteOfCrossRight (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (x : CrossProfiles C C') : AbsoluteHom C' := by
  classical
  exact if hx : AbsoluteCondition C' x.1 then ⟨x.1, hx⟩ else
    Classical.choice (absoluteNonemptyOfAdmissible C')

omit [Fintype D] in
@[simp] lemma absoluteOfCrossLeft_of_valid
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    {x : CrossProfiles C C'} (hx : AbsoluteCondition C x.1) :
    absoluteOfCrossLeft C C' x = ⟨x.1, hx⟩ := by
  simp [absoluteOfCrossLeft, hx]

omit [Fintype D] in
@[simp] lemma absoluteOfCrossRight_of_valid
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    {x : CrossProfiles C C'} (hx : AbsoluteCondition C' x.1) :
    absoluteOfCrossRight C C' x = ⟨x.1, hx⟩ := by
  simp [absoluteOfCrossRight, hx]

@[simp] lemma absoluteOfCrossLeft_crossLeftOfAbsolute
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (x : AbsoluteHom C) :
    absoluteOfCrossLeft C C' (crossLeftOfAbsolute C C' x) = x := by
  have hx : AbsoluteCondition C (crossLeftOfAbsolute C C' x).1 := x.2
  rw [absoluteOfCrossLeft_of_valid C C' hx]
  apply Subtype.ext
  rfl

@[simp] lemma absoluteOfCrossRight_crossRightOfAbsolute
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (x : AbsoluteHom C') :
    absoluteOfCrossRight C C' (crossRightOfAbsolute C C' x) = x := by
  have hx : AbsoluteCondition C' (crossRightOfAbsolute C C' x).1 := x.2
  rw [absoluteOfCrossRight_of_valid C C' hx]
  apply Subtype.ext
  rfl

/-- The exact high absolute-current law after the Step-1 revelation. -/
noncomputable def planarFirstAbsoluteLaw
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C'] :
    PMF (AbsoluteHom C') :=
  (TorusLimit.RaySpinkaM2.normalizedSupportedPMF (crossRightLaw C C')).map
    (absoluteOfCrossRight C C')

/-- The exact low absolute-current law after the Step-1 revelation. -/
noncomputable def planarSecondAbsoluteLaw
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C'] :
    PMF (AbsoluteHom C) :=
  (TorusLimit.RaySpinkaM2.normalizedSupportedPMF (crossLeftLaw C C')).map
    (absoluteOfCrossLeft C C')

/-- The static ordered absolute pair, reordered as `(dominant, dominated)`. -/
noncomputable def planarAbsoluteProfileOrderedPMF
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') : PMF (AbsoluteHom C' × AbsoluteHom C) :=
  (planarAbsoluteOrderedPMF C C' hCC').map fun p =>
    (absoluteOfCrossRight C C' p.2, absoluteOfCrossLeft C C' p.1)

lemma absoluteCondition_left_of_mem_ordered_support
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') {p : CrossProfiles C C' × CrossProfiles C C'}
    (hp : p ∈ (planarAbsoluteOrderedPMF C C' hCC').support) :
    AbsoluteCondition C p.1.1 := by
  have hm : p.1 ∈ ((planarAbsoluteOrderedPMF C C' hCC').map Prod.fst).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨p, hp, rfl⟩
  rw [planarAbsoluteOrderedPMF_map_fst] at hm
  by_contra hx
  apply hm
  simp [TorusLimit.RaySpinkaM2.normalizedSupportedPMF_apply,
    crossLeftLaw, absoluteRawWeight, hx]

lemma absoluteCondition_right_of_mem_ordered_support
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') {p : CrossProfiles C C' × CrossProfiles C C'}
    (hp : p ∈ (planarAbsoluteOrderedPMF C C' hCC').support) :
    AbsoluteCondition C' p.2.1 := by
  have hm : p.2 ∈ ((planarAbsoluteOrderedPMF C C' hCC').map Prod.snd).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨p, hp, rfl⟩
  rw [planarAbsoluteOrderedPMF_map_snd] at hm
  by_contra hx
  apply hm
  simp [TorusLimit.RaySpinkaM2.normalizedSupportedPMF_apply,
    crossRightLaw, absoluteRawWeight, hx]

/-- Positive-mass ordered absolute pairs have the source orientation
`|h'| ≤ |h|` at every current-domain vertex. -/
theorem planarAbsoluteProfileOrderedPMF_abs_le
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') {p : AbsoluteHom C' × AbsoluteHom C}
    (hp : p ∈ (planarAbsoluteProfileOrderedPMF C C' hCC').support) (v : D) :
    p.2.1.1 v ≤ p.1.1.1 v := by
  rw [planarAbsoluteProfileOrderedPMF, PMF.mem_support_map_iff] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hl := absoluteCondition_left_of_mem_ordered_support C C' hCC' hq
  have hr := absoluteCondition_right_of_mem_ordered_support C C' hCC' hq
  have ho := planarAbsoluteOrderedPMF_ordered C C' hCC' hq
  change (absoluteOfCrossLeft C C' q.1).1.1 v ≤
    (absoluteOfCrossRight C C' q.2).1.1 v
  rw [absoluteOfCrossLeft_of_valid C C' hl, absoluteOfCrossRight_of_valid C C' hr]
  exact ho v

@[simp] theorem planarAbsoluteProfileOrderedPMF_map_fst
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') :
    (planarAbsoluteProfileOrderedPMF C C' hCC').map Prod.fst =
      planarFirstAbsoluteLaw C C' := by
  rw [planarAbsoluteProfileOrderedPMF, planarFirstAbsoluteLaw, PMF.map_comp]
  change (planarAbsoluteOrderedPMF C C' hCC').map
    ((absoluteOfCrossRight C C') ∘ Prod.snd) = _
  rw [← PMF.map_comp, planarAbsoluteOrderedPMF_map_snd]

@[simp] theorem planarAbsoluteProfileOrderedPMF_map_snd
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') :
    (planarAbsoluteProfileOrderedPMF C C' hCC').map Prod.snd =
      planarSecondAbsoluteLaw C C' := by
  rw [planarAbsoluteProfileOrderedPMF, planarSecondAbsoluteLaw, PMF.map_comp]
  change (planarAbsoluteOrderedPMF C C' hCC').map
    ((absoluteOfCrossLeft C C') ∘ Prod.fst) = _
  rw [← PMF.map_comp, planarAbsoluteOrderedPMF_map_fst]


/-- Sum a function on the low side of the common union carrier. -/
lemma sum_crossProfiles_left (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (K : PlanarProfile D → ℝ) :
    (∑ a : CrossProfiles C C', if AbsoluteCondition C a.1 then K a.1 else 0) =
      ∑ a : AbsoluteHom C, K a.1 := by
  let e : AbsoluteHom C ≃ {a : CrossProfiles C C' // AbsoluteCondition C a.1} :=
    Equiv.mk
      (fun a => (⟨⟨a.1, Or.inl a.2⟩, a.2⟩ :
        {a : CrossProfiles C C' // AbsoluteCondition C a.1}))
      (fun a => (⟨a.1.1, a.2⟩ : AbsoluteHom C)) (fun _ => rfl) (fun _ => rfl)
  calc
    (∑ a : CrossProfiles C C', if AbsoluteCondition C a.1 then K a.1 else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : CrossProfiles C C' => AbsoluteCondition C a.1),
          K a.1 := by rw [Finset.sum_filter]
    _ = ∑ a : {a : CrossProfiles C C' // AbsoluteCondition C a.1}, K a.1.1 := by
      apply Finset.sum_subtype
      simp
    _ = ∑ a : AbsoluteHom C, K a.1 := by
      symm
      exact Fintype.sum_equiv e (fun a => K a.1) (fun a => K a.1.1) (fun _ => rfl)

/-- Sum a function on the high side of the common union carrier. -/
lemma sum_crossProfiles_right (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (K : PlanarProfile D → ℝ) :
    (∑ a : CrossProfiles C C', if AbsoluteCondition C' a.1 then K a.1 else 0) =
      ∑ a : AbsoluteHom C', K a.1 := by
  let e : AbsoluteHom C' ≃ {a : CrossProfiles C C' // AbsoluteCondition C' a.1} :=
    Equiv.mk
      (fun a => (⟨⟨a.1, Or.inr a.2⟩, a.2⟩ :
        {a : CrossProfiles C C' // AbsoluteCondition C' a.1}))
      (fun a => (⟨a.1.1, a.2⟩ : AbsoluteHom C')) (fun _ => rfl) (fun _ => rfl)
  calc
    (∑ a : CrossProfiles C C', if AbsoluteCondition C' a.1 then K a.1 else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : CrossProfiles C C' => AbsoluteCondition C' a.1),
          K a.1 := by rw [Finset.sum_filter]
    _ = ∑ a : {a : CrossProfiles C C' // AbsoluteCondition C' a.1}, K a.1.1 := by
      apply Finset.sum_subtype
      simp
    _ = ∑ a : AbsoluteHom C', K a.1 := by
      symm
      exact Fintype.sum_equiv e (fun a => K a.1) (fun a => K a.1.1) (fun _ => rfl)

lemma sum_crossLeftLaw_weight (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] :
    (∑ x, (crossLeftLaw C C').weight x) = ∑ x : AbsoluteHom C, profileWeight C x := by
  simpa [crossLeftLaw, absoluteRawWeight, profileWeight] using
    (sum_crossProfiles_left C C'
      (fun x => 2 ^ Fintype.card (FreeComponent x C.Bpos)))

lemma sum_crossRightLaw_weight (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] :
    (∑ x, (crossRightLaw C C').weight x) = ∑ x : AbsoluteHom C', profileWeight C' x := by
  simpa [crossRightLaw, absoluteRawWeight, profileWeight] using
    (sum_crossProfiles_right C C'
      (fun x => 2 ^ Fintype.card (FreeComponent x C'.Bpos)))

/-- The low absolute current law has exactly the source signed-fibre weight. -/
theorem planarSecondAbsoluteLaw_apply (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (y : AbsoluteHom C) :
    planarSecondAbsoluteLaw C C' y =
      ENNReal.ofReal (profileWeight C y / ∑ x : AbsoluteHom C, profileWeight C x) := by
  classical
  rw [planarSecondAbsoluteLaw, PMF.map_apply,
    tsum_eq_single (crossLeftOfAbsolute C C' y)]
  · have heq : y = absoluteOfCrossLeft C C' (crossLeftOfAbsolute C C' y) :=
      (absoluteOfCrossLeft_crossLeftOfAbsolute C C' y).symm
    rw [if_pos heq, TorusLimit.RaySpinkaM2.normalizedSupportedPMF_apply]
    have hw : (crossLeftLaw C C').weight (crossLeftOfAbsolute C C' y) =
        profileWeight C y := absoluteRawWeight_eq_profileWeight C y
    rw [hw, sum_crossLeftLaw_weight]
  · intro x hx
    by_cases hxC : AbsoluteCondition C x.1
    · have hy : y ≠ absoluteOfCrossLeft C C' x := by
        intro heq
        apply hx
        apply Subtype.ext
        change x.1 = y.1
        have hv := congrArg (fun z : AbsoluteHom C => z.1) heq.symm
        simpa only [absoluteOfCrossLeft_of_valid C C' hxC] using hv
      simp [hy]
    · simp [TorusLimit.RaySpinkaM2.normalizedSupportedPMF_apply,
        crossLeftLaw, absoluteRawWeight, hxC]

/-- The high absolute current law has exactly the source signed-fibre weight. -/
theorem planarFirstAbsoluteLaw_apply (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (y : AbsoluteHom C') :
    planarFirstAbsoluteLaw C C' y =
      ENNReal.ofReal (profileWeight C' y / ∑ x : AbsoluteHom C', profileWeight C' x) := by
  classical
  rw [planarFirstAbsoluteLaw, PMF.map_apply,
    tsum_eq_single (crossRightOfAbsolute C C' y)]
  · have heq : y = absoluteOfCrossRight C C' (crossRightOfAbsolute C C' y) :=
      (absoluteOfCrossRight_crossRightOfAbsolute C C' y).symm
    rw [if_pos heq, TorusLimit.RaySpinkaM2.normalizedSupportedPMF_apply]
    have hw : (crossRightLaw C C').weight (crossRightOfAbsolute C C' y) =
        profileWeight C' y := absoluteRawWeight_eq_profileWeight C' y
    rw [hw, sum_crossRightLaw_weight]
  · intro x hx
    by_cases hxC : AbsoluteCondition C' x.1
    · have hy : y ≠ absoluteOfCrossRight C C' x := by
        intro heq
        apply hx
        apply Subtype.ext
        change x.1 = y.1
        have hv := congrArg (fun z : AbsoluteHom C' => z.1) heq.symm
        simpa only [absoluteOfCrossRight_of_valid C C' hxC] using hv
      simp [hy]
    · simp [TorusLimit.RaySpinkaM2.normalizedSupportedPMF_apply,
        crossRightLaw, absoluteRawWeight, hxC]

/-- Low absolute point mass as an explicit ratio of finite fibres. -/
theorem planarSecondAbsoluteLaw_apply_fibre (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (y : AbsoluteHom C) :
    planarSecondAbsoluteLaw C C' y =
      (Fintype.card {h : SignedHom C // absoluteOfSignedHom C h = y} : ℝ≥0∞) /
        (Fintype.card (SignedHom C) : ℝ≥0∞) := by
  rw [planarSecondAbsoluteLaw_apply,
    ENNReal.ofReal_div_of_pos (profileWeight_sum_pos C)]
  have hc : profileWeight C y =
      (Fintype.card {h : SignedHom C // absoluteOfSignedHom C h = y} : ℝ) := by
    rw [card_adapted_signed_fiber C y]
    simp [profileWeight]
  rw [hc, ← card_signedHom_cast C]
  simp only [ENNReal.ofReal_natCast]

/-- High absolute point mass as an explicit ratio of finite fibres. -/
theorem planarFirstAbsoluteLaw_apply_fibre (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (y : AbsoluteHom C') :
    planarFirstAbsoluteLaw C C' y =
      (Fintype.card {h : SignedHom C' // absoluteOfSignedHom C' h = y} : ℝ≥0∞) /
        (Fintype.card (SignedHom C') : ℝ≥0∞) := by
  rw [planarFirstAbsoluteLaw_apply,
    ENNReal.ofReal_div_of_pos (profileWeight_sum_pos C')]
  have hc : profileWeight C' y =
      (Fintype.card {h : SignedHom C' // absoluteOfSignedHom C' h = y} : ℝ) := by
    rw [card_adapted_signed_fiber C' y]
    simp [profileWeight]
  rw [hc, ← card_signedHom_cast C']
  simp only [ENNReal.ofReal_natCast]


noncomputable local instance signedFiberNonempty (C : PlanarBoundaryData D)
    [Admissible C] :
    ∀ x : AbsoluteHom C, Nonempty {h : SignedHom C // absoluteOfSignedHom C h = x} := by
  intro x
  obtain ⟨h, hh⟩ := absoluteOfSignedHom_surjective C x
  exact ⟨⟨h, hh⟩⟩

/-- Pair independent fair signs over one retained ordered absolute pair. -/
noncomputable def planarSignedLift
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (ρ : PMF (AbsoluteHom C' × AbsoluteHom C)) : PMF (SignedHom C' × SignedHom C) :=
  ρ.bind fun x =>
    (uniformFiberPMF (absoluteOfSignedHom C') x.1).bind fun h =>
      (uniformFiberPMF (absoluteOfSignedHom C) x.2).map fun h' => (h, h')

/-- The first marginal of any signed lift is the fibre disintegration of the
first absolute marginal. -/
theorem planarSignedLift_map_fst
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (ρ : PMF (AbsoluteHom C' × AbsoluteHom C)) :
    (planarSignedLift C C' ρ).map Prod.fst =
      (ρ.map Prod.fst).bind (uniformFiberPMF (absoluteOfSignedHom C')) := by
  classical
  simp only [planarSignedLift, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (x : AbsoluteHom C' × AbsoluteHom C) (h : SignedHom C') :
      (uniformFiberPMF (absoluteOfSignedHom C) x.2).map
        (fun _ : SignedHom C => h) = PMF.pure h := by
    convert PMF.map_const (uniformFiberPMF (absoluteOfSignedHom C) x.2) h
    rfl
  simp_rw [hconst]
  simp only [PMF.bind_pure, PMF.bind_map, Function.comp_def]

/-- The second marginal of any signed lift is the fibre disintegration of the
second absolute marginal. -/
theorem planarSignedLift_map_snd
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (ρ : PMF (AbsoluteHom C' × AbsoluteHom C)) :
    (planarSignedLift C C' ρ).map Prod.snd =
      (ρ.map Prod.snd).bind (uniformFiberPMF (absoluteOfSignedHom C)) := by
  classical
  simp only [planarSignedLift, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hid (x : AbsoluteHom C' × AbsoluteHom C) :
      (uniformFiberPMF (absoluteOfSignedHom C) x.2).map (fun h' => h') =
        uniformFiberPMF (absoluteOfSignedHom C) x.2 := by
    convert PMF.map_id (uniformFiberPMF (absoluteOfSignedHom C) x.2)
    rfl
  simp_rw [hid]
  simp only [PMF.bind_const, PMF.bind_map, Function.comp_def]

/-- Domination on the absolute input support is inherited by the signed output
 support, with the source orientation `|h'| ≤ |h|`. -/
theorem planarSignedLift_abs_le
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (ρ : PMF (AbsoluteHom C' × AbsoluteHom C))
    (hρ : ∀ x ∈ ρ.support, ∀ v : D, x.2.1.1 v ≤ x.1.1.1 v)
    {p : SignedHom C' × SignedHom C} (hp : p ∈ (planarSignedLift C C' ρ).support) :
    ∀ v : D, |p.2.1.1 v| ≤ |p.1.1.1 v| := by
  rw [planarSignedLift, PMF.mem_support_bind_iff] at hp
  obtain ⟨x, hx, hp⟩ := hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨a, ha, hp⟩ := hp
  rw [PMF.mem_support_map_iff] at hp
  obtain ⟨b, hb, rfl⟩ := hp
  have hfa : absoluteOfSignedHom C' a = x.1 := by
    by_contra hne
    apply ha
    simp [uniformFiberPMF_apply, hne]
  have hfb : absoluteOfSignedHom C b = x.2 := by
    by_contra hne
    apply hb
    simp [uniformFiberPMF_apply, hne]
  intro v
  have hfa' : |a.1.1 v| = x.1.1.1 v :=
    congrArg (fun z : AbsoluteHom C' => z.1.1 v) hfa
  have hfb' : |b.1.1 v| = x.2.1.1 v :=
    congrArg (fun z : AbsoluteHom C => z.1.1 v) hfb
  calc
    |b.1.1 v| = x.2.1.1 v := hfb'
    _ ≤ x.1.1.1 v := hρ x hx v
    _ = |a.1.1 v| := hfa'.symm

/-- The actual signed ordered joint PMF on `(h,h')`.  It is not an independent
product: both coordinates retain the same correlated absolute FKG pair. -/
noncomputable def planarSignedAbsoluteOrderedPMF
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') : PMF (SignedHom C' × SignedHom C) :=
  planarSignedLift C C' (planarAbsoluteProfileOrderedPMF C C' hCC')

/-- Exact first current law: the uniform signed height law on the dominant
boundary data. -/
@[simp] theorem planarSignedAbsoluteOrderedPMF_map_fst
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') :
    (planarSignedAbsoluteOrderedPMF C C' hCC').map Prod.fst =
      PMF.uniformOfFintype (SignedHom C') := by
  rw [planarSignedAbsoluteOrderedPMF, planarSignedLift_map_fst,
    planarAbsoluteProfileOrderedPMF_map_fst]
  apply bind_uniformFiberPMF
  intro h
  convert planarFirstAbsoluteLaw_apply_fibre C C' (absoluteOfSignedHom C' h) using 1
  congr
  funext a
  exact Subsingleton.elim _ _

/-- Exact second current law: the uniform signed height law on the dominated
boundary data. -/
@[simp] theorem planarSignedAbsoluteOrderedPMF_map_snd
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') :
    (planarSignedAbsoluteOrderedPMF C C' hCC').map Prod.snd =
      PMF.uniformOfFintype (SignedHom C) := by
  rw [planarSignedAbsoluteOrderedPMF, planarSignedLift_map_snd,
    planarAbsoluteProfileOrderedPMF_map_snd]
  apply bind_uniformFiberPMF
  intro h
  convert planarSecondAbsoluteLaw_apply_fibre C C' (absoluteOfSignedHom C h) using 1
  congr
  funext a
  exact Subsingleton.elim _ _

/-- Pathwise absolute domination on the actual ordered joint support. -/
theorem planarSignedAbsoluteOrderedPMF_abs_le
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') {p : SignedHom C' × SignedHom C}
    (hp : p ∈ (planarSignedAbsoluteOrderedPMF C C' hCC').support) (v : D) :
    |p.2.1.1 v| ≤ |p.1.1.1 v| := by
  apply planarSignedLift_abs_le C C' _ _ hp v
  intro x hx
  exact planarAbsoluteProfileOrderedPMF_abs_le C C' hCC' hx

/-- A second supported point forces its second signed height to zero wherever
the first signed height is zero. -/
theorem eq_zero_of_mem_planarSignedAbsoluteOrderedPMF_support
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') {p : SignedHom C' × SignedHom C}
    (hp : p ∈ (planarSignedAbsoluteOrderedPMF C C' hCC').support)
    {v : D} (hv : p.1.1.1 v = 0) : p.2.1.1 v = 0 := by
  exact eq_zero_of_abs_le_of_eq_zero hv
    (planarSignedAbsoluteOrderedPMF_abs_le C C' hCC' hp v)

/-- Fair sign-only interior modifications preserve ordered support: changing
both signed heights within their existing absolute fibres cannot destroy the
pathwise comparison. -/
theorem abs_le_of_mem_planarSignedLift_of_same_profiles
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (ρ : PMF (AbsoluteHom C' × AbsoluteHom C))
    (hρ : ∀ x ∈ ρ.support, ∀ v : D, x.2.1.1 v ≤ x.1.1.1 v)
    {p q : SignedHom C' × SignedHom C} (hp : p ∈ (planarSignedLift C C' ρ).support)
    (hfst : absoluteOfSignedHom C' q.1 = absoluteOfSignedHom C' p.1)
    (hsnd : absoluteOfSignedHom C q.2 = absoluteOfSignedHom C p.2) (v : D) :
    |q.2.1.1 v| ≤ |q.1.1.1 v| := by
  calc
    |q.2.1.1 v| = (absoluteOfSignedHom C q.2).1.1 v := rfl
    _ = (absoluteOfSignedHom C p.2).1.1 v :=
      congrArg (fun z : AbsoluteHom C => z.1.1 v) hsnd
    _ = |p.2.1.1 v| := rfl
    _ ≤ |p.1.1.1 v| := planarSignedLift_abs_le C C' ρ hρ hp v
    _ = (absoluteOfSignedHom C' p.1).1.1 v := rfl
    _ = (absoluteOfSignedHom C' q.1).1.1 v :=
      (congrArg (fun z : AbsoluteHom C' => z.1.1 v) hfst).symm
    _ = |q.1.1.1 v| := rfl


/-- Extend a finite signed current height by zero outside its domain. -/
noncomputable def ambientSignedHeight {C : PlanarBoundaryData D} (h : SignedHom C) :
    InfiniteVolume.Lattice → ℤ := by
  classical
  exact fun z => if hz : z ∈ D then h.1.1 ⟨z, hz⟩ else 0

omit [Fintype D] in
@[simp] lemma ambientSignedHeight_of_mem {C : PlanarBoundaryData D}
    (h : SignedHom C) {z : InfiniteVolume.Lattice} (hz : z ∈ D) :
    ambientSignedHeight h z = h.1.1 ⟨z, hz⟩ := by
  simp [ambientSignedHeight, hz]

omit [Fintype D] in
@[simp] lemma ambientSignedHeight_of_not_mem {C : PlanarBoundaryData D}
    (h : SignedHom C) {z : InfiniteVolume.Lattice} (hz : z ∉ D) :
    ambientSignedHeight h z = 0 := by
  simp [ambientSignedHeight, hz]

/-- Ambient absolute domination on the whole lattice for every supported
ordered pair.  Outside the current domain both extensions are zero. -/
theorem ambientSignedHeight_abs_le_of_mem_support
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') {p : SignedHom C' × SignedHom C}
    (hp : p ∈ (planarSignedAbsoluteOrderedPMF C C' hCC').support)
    (z : InfiniteVolume.Lattice) :
    |ambientSignedHeight p.2 z| ≤ |ambientSignedHeight p.1 z| := by
  by_cases hz : z ∈ D
  · simp only [ambientSignedHeight_of_mem _ hz]
    exact planarSignedAbsoluteOrderedPMF_abs_le C C' hCC' hp ⟨z, hz⟩
  · simp [ambientSignedHeight_of_not_mem _ hz]

/-- Recertify any zero level circuit of the first supported height for the
second height, using only ordered joint support. -/
noncomputable def recertifySecondZeroHeightLoop
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') {p : SignedHom C' × SignedHom C}
    (hp : p ∈ (planarSignedAbsoluteOrderedPMF C C' hCC').support)
    {v : InfiniteVolume.Lattice} {γ : CertifiedLevelLoop (ambientSignedHeight p.1) v 6}
    (hzero : ∀ z ∈ γ.circuit, ambientSignedHeight p.1 z = 0) :
    CertifiedLevelLoop (ambientSignedHeight p.2) v 6 :=
  recertifyZeroHeightLoop γ hzero fun z _ => ambientSignedHeight_abs_le_of_mem_support
    C C' hCC' hp z

/-- Literal support-aware common-zero client: the old client's separate
universal domination premise is replaced by membership in this joint law's
support. -/
theorem commonZeroHeightLoop_of_mem_planarSignedAbsoluteOrderedPMF_support
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') {p : SignedHom C' × SignedHom C}
    (hp : p ∈ (planarSignedAbsoluteOrderedPMF C C' hCC').support)
    {v : InfiniteVolume.Lattice} {new : AdaptiveLoopState v}
    (loops : Finset (CertifiedLevelLoop (ambientSignedHeight p.1) v 6))
    (hloops : loops.Nonempty)
    (hstate :
      let γ := outermostEnclosedLoop loops hloops
      new.prime = some γ.enclosed ∧ new.unprimed = γ.enclosed ∧
        new.succeeded = true)
    (hzero : ∀ z ∈ (outermostEnclosedLoop loops hloops).circuit,
      ambientSignedHeight p.1 z = 0) :
    CommonZeroHeightLoop new (ambientSignedHeight p.1) (ambientSignedHeight p.2) := by
  exact commonZeroHeightLoop_of_abs_le loops hloops hstate hzero
    (fun z _ => ambientSignedHeight_abs_le_of_mem_support C C' hCC' hp z)

section Revelation

variable {R : Type*}

/-- The Step-2 kernel after one fixed Step-1 revelation.  The two boundary
families are the already shifted current laws supplied by that revelation;
no independent-product predecessor is used. -/
noncomputable def stepOneAbsoluteOrderedKernel
    (low high : R → PlanarBoundaryData D)
    [∀ r, Admissible (low r)] [∀ r, Admissible (high r)]
    (horder : ∀ r, BoundaryOrder (low r) (high r)) (r : R) :
    PMF (SignedHom (high r) × SignedHom (low r)) :=
  planarSignedAbsoluteOrderedPMF (low r) (high r) (horder r)

/-- Mix the Step-2 conditional kernels over the actual Step-1 revelation law. -/
noncomputable def stepOneAbsoluteOrderedLaw
    (low high : R → PlanarBoundaryData D)
    [∀ r, Admissible (low r)] [∀ r, Admissible (high r)]
    (horder : ∀ r, BoundaryOrder (low r) (high r)) (θ : PMF R) :
    PMF (Σ r, SignedHom (high r) × SignedHom (low r)) :=
  θ.bind fun r => (stepOneAbsoluteOrderedKernel low high horder r).map fun p => ⟨r, p⟩

/-- Forgetting the sampled current pair recovers the Step-1 revelation law. -/
@[simp] theorem stepOneAbsoluteOrderedLaw_map_revelation
    (low high : R → PlanarBoundaryData D)
    [∀ r, Admissible (low r)] [∀ r, Admissible (high r)]
    (horder : ∀ r, BoundaryOrder (low r) (high r)) (θ : PMF R) :
    (stepOneAbsoluteOrderedLaw low high horder θ).map Sigma.fst = θ := by
  classical
  simp only [stepOneAbsoluteOrderedLaw, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  have hconst (r : R) :
      (stepOneAbsoluteOrderedKernel low high horder r).map (fun _ => r) = PMF.pure r := by
    convert PMF.map_const (stepOneAbsoluteOrderedKernel low high horder r) r
    rfl
  simp_rw [hconst]
  exact PMF.bind_pure θ

/-- Exact mixture of the current first signed-height laws. -/
theorem stepOneAbsoluteOrderedLaw_map_currentFirst
    (low high : R → PlanarBoundaryData D)
    [∀ r, Admissible (low r)] [∀ r, Admissible (high r)]
    (horder : ∀ r, BoundaryOrder (low r) (high r)) (θ : PMF R) :
    (stepOneAbsoluteOrderedLaw low high horder θ).map
        (fun q => ⟨q.1, q.2.1⟩ : (Σ r, SignedHom (high r) × SignedHom (low r)) →
          Σ r, SignedHom (high r)) =
      θ.bind fun r => (PMF.uniformOfFintype (SignedHom (high r))).map fun h => ⟨r, h⟩ := by
  classical
  simp only [stepOneAbsoluteOrderedLaw, stepOneAbsoluteOrderedKernel,
    PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1
  funext r
  change PMF.map ((fun h => (⟨r, h⟩ : Σ r, SignedHom (high r))) ∘ Prod.fst)
    (planarSignedAbsoluteOrderedPMF (low r) (high r) (horder r)) = _
  rw [← PMF.map_comp, planarSignedAbsoluteOrderedPMF_map_fst]

/-- Exact mixture of the current second signed-height laws. -/
theorem stepOneAbsoluteOrderedLaw_map_currentSecond
    (low high : R → PlanarBoundaryData D)
    [∀ r, Admissible (low r)] [∀ r, Admissible (high r)]
    (horder : ∀ r, BoundaryOrder (low r) (high r)) (θ : PMF R) :
    (stepOneAbsoluteOrderedLaw low high horder θ).map
        (fun q => ⟨q.1, q.2.2⟩ : (Σ r, SignedHom (high r) × SignedHom (low r)) →
          Σ r, SignedHom (low r)) =
      θ.bind fun r => (PMF.uniformOfFintype (SignedHom (low r))).map fun h => ⟨r, h⟩ := by
  classical
  simp only [stepOneAbsoluteOrderedLaw, stepOneAbsoluteOrderedKernel,
    PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1
  funext r
  change PMF.map ((fun h => (⟨r, h⟩ : Σ r, SignedHom (low r))) ∘ Prod.snd)
    (planarSignedAbsoluteOrderedPMF (low r) (high r) (horder r)) = _
  rw [← PMF.map_comp, planarSignedAbsoluteOrderedPMF_map_snd]

/-- Domination is retained pathwise after mixing over the revelation: the
charged sigma sample carries its own boundary data and ordered pair. -/
theorem stepOneAbsoluteOrderedLaw_abs_le
    (low high : R → PlanarBoundaryData D)
    [∀ r, Admissible (low r)] [∀ r, Admissible (high r)]
    (horder : ∀ r, BoundaryOrder (low r) (high r)) (θ : PMF R)
    {q : Σ r, SignedHom (high r) × SignedHom (low r)}
    (hq : q ∈ (stepOneAbsoluteOrderedLaw low high horder θ).support) (v : D) :
    |q.2.2.1.1 v| ≤ |q.2.1.1.1 v| := by
  rw [stepOneAbsoluteOrderedLaw, PMF.mem_support_bind_iff] at hq
  obtain ⟨r, _hr, hq⟩ := hq
  rw [PMF.mem_support_map_iff] at hq
  obtain ⟨p, hp, heq⟩ := hq
  cases heq
  exact planarSignedAbsoluteOrderedPMF_abs_le (low r) (high r) (horder r) hp v

end Revelation

end Planar

end SquareIce.RaySpinka.AdaptiveAbsoluteOrdered
