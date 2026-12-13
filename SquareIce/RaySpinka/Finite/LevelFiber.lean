import SquareIce.RaySpinka.Finite.ActualReflection

/-!
# Finite uniform fibers for reflection at an arbitrary essential level

The existing finite-colouring reflection negates colours across a colour-zero
circuit.  An essential circuit instead has an arbitrary even height `H`.
This module implements its literal finite-colouring shadow
`c ↦ 2 * (H : ZMod 3) - c` on a certified compatible extension fiber.

The compatible extension carrier includes the exact crossing/frozen-boundary
conditions.  Reflection is an equivalence of that full carrier, and hence
preserves its normalized uniform PMF (and its pushforward to colourings).
Along an inside path the integer colour lift is negated, so a nonzero sign is
fair.  A separate constructor instantiates the existing essential-history
interface when every extension of an observed pattern is compatible.

No exhaustive outermost catalogue, stopped multistep law, or infinite-volume
measure preservation is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance levelFiberPropDecidable1 (p : Prop) : Decidable p := Classical.propDecidable p

variable {V K : Type*}

/-- Reflection of colours about `p` inside `R`, fixing values outside. -/
def regionLevelReflect (R : Finset V) (p : ZMod 3) (c : V → ZMod 3) :
    V → ZMod 3 := fun v => if v ∈ R then 2 * p - c v else c v

@[simp] lemma regionLevelReflect_of_mem {R : Finset V} {p : ZMod 3}
    {c : V → ZMod 3} {v : V} (hv : v ∈ R) :
    regionLevelReflect R p c v = 2 * p - c v := by
  simp [regionLevelReflect, hv]

@[simp] lemma regionLevelReflect_of_not_mem {R : Finset V} {p : ZMod 3}
    {c : V → ZMod 3} {v : V} (hv : v ∉ R) :
    regionLevelReflect R p c v = c v := by
  simp [regionLevelReflect, hv]

lemma regionLevelReflect_regionLevelReflect (R : Finset V) (p : ZMod 3)
    (c : V → ZMod 3) : regionLevelReflect R p (regionLevelReflect R p c) = c := by
  funext v
  by_cases hv : v ∈ R <;> simp [regionLevelReflect, hv]

/-- At pivot zero this is exactly the previously formalized region negation. -/
lemma regionLevelReflect_zero [Fintype V] (R : Finset V) (c : V → ZMod 3) :
    regionLevelReflect R 0 c = regionNeg R c := by
  funext v
  by_cases hv : v ∈ R <;> simp [regionLevelReflect, regionNeg, hv]

/-- The finite-colouring map is literally the mod-three reduction of the
actual exact-level height reflection from `RaySpinkaActualReflection`. -/
lemma cast_reflectHeightWithin (R : Finset (ℤ × ℤ)) (H : ℤ)
    (h : ℤ × ℤ → ℤ) :
    (fun z => ((reflectHeightWithin R H h z : ℤ) : ZMod 3)) =
      regionLevelReflect R (H : ZMod 3) (fun z => (h z : ZMod 3)) := by
  funext z
  by_cases hz : z ∈ R
  · simp only [reflectHeightWithin_of_mem hz, regionLevelReflect_of_mem hz,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  · simp [reflectHeightWithin, regionLevelReflect, hz]

section

variable [Fintype V] [Fintype K]

/-- Exact conditions for reflection about level `p`: no frozen vertex is
resampled and every edge crossing `R` has its inside endpoint on level `p`. -/
def LevelReflectionCompatible (M : FiniteColoringModel V) (R : Finset V)
    (p : ZMod 3) (c : Coloring M) : Prop :=
  Disjoint R M.frozen ∧
    (∀ v w, M.Adj v w → v ∈ R → w ∉ R → c.1 v = p) ∧
    (∀ v w, M.Adj v w → v ∉ R → w ∈ R → c.1 w = p)

lemma regionLevelReflect_proper {M : FiniteColoringModel V} {R : Finset V}
    {p : ZMod 3} {c : Coloring M} (hc : LevelReflectionCompatible M R p c) :
    (∀ v w, M.Adj v w →
      regionLevelReflect R p c.1 v ≠ regionLevelReflect R p c.1 w) ∧
      ∀ v ∈ M.frozen, regionLevelReflect R p c.1 v = M.boundary v := by
  obtain ⟨hfrozen, hout, hin⟩ := hc
  have hpivot : 2 * p - p = p := by ring
  constructor
  · intro v w hvw
    by_cases hv : v ∈ R <;> by_cases hw : w ∈ R
    · intro heq
      rw [regionLevelReflect_of_mem hv, regionLevelReflect_of_mem hw] at heq
      exact c.2.1 v w hvw (sub_right_injective heq)
    · have hne := c.2.1 v w hvw
      rw [hout v w hvw hv hw] at hne
      simpa only [regionLevelReflect_of_mem hv, regionLevelReflect_of_not_mem hw,
        hout v w hvw hv hw, hpivot] using hne
    · have hne := c.2.1 v w hvw
      rw [hin v w hvw hv hw] at hne
      simpa only [regionLevelReflect_of_not_mem hv, regionLevelReflect_of_mem hw,
        hin v w hvw hv hw, hpivot] using hne
    · simpa only [regionLevelReflect_of_not_mem hv, regionLevelReflect_of_not_mem hw]
        using c.2.1 v w hvw
  · intro v hv
    have hvR : v ∉ R := by
      intro hvR
      exact (Finset.disjoint_left.mp hfrozen hvR) hv
    rw [regionLevelReflect_of_not_mem hvR]
    exact c.2.2 v hv

/-- A compatible proper colouring reflected about an arbitrary level. -/
def levelReflectedColoring {M : FiniteColoringModel V} {R : Finset V}
    {p : ZMod 3} {c : Coloring M} (hc : LevelReflectionCompatible M R p c) :
    Coloring M := ⟨regionLevelReflect R p c.1, regionLevelReflect_proper hc⟩

@[simp] lemma levelReflectedColoring_apply_of_mem {M : FiniteColoringModel V}
    {R : Finset V} {p : ZMod 3} {c : Coloring M}
    (hc : LevelReflectionCompatible M R p c) {v : V} (hv : v ∈ R) :
    (levelReflectedColoring hc).1 v = 2 * p - c.1 v := by
  exact regionLevelReflect_of_mem hv

@[simp] lemma levelReflectedColoring_apply_of_not_mem {M : FiniteColoringModel V}
    {R : Finset V} {p : ZMod 3} {c : Coloring M}
    (hc : LevelReflectionCompatible M R p c) {v : V} (hv : v ∉ R) :
    (levelReflectedColoring hc).1 v = c.1 v := by
  exact regionLevelReflect_of_not_mem hv

lemma levelReflectionCompatible_reflected {M : FiniteColoringModel V}
    {R : Finset V} {p : ZMod 3} {c : Coloring M}
    (hc : LevelReflectionCompatible M R p c) :
    LevelReflectionCompatible M R p (levelReflectedColoring hc) := by
  obtain ⟨hfrozen, hout, hin⟩ := hc
  have hpivot : 2 * p - p = p := by ring
  refine ⟨hfrozen, ?_, ?_⟩
  · intro v w hvw hv hw
    change regionLevelReflect R p c.1 v = p
    rw [regionLevelReflect_of_mem hv, hout v w hvw hv hw, hpivot]
  · intro v w hvw hv hw
    change regionLevelReflect R p c.1 w = p
    rw [regionLevelReflect_of_mem hw, hin v w hvw hv hw, hpivot]

@[simp] lemma levelReflectedColoring_reflected {M : FiniteColoringModel V}
    {R : Finset V} {p : ZMod 3} {c : Coloring M}
    (hc : LevelReflectionCompatible M R p c) :
    levelReflectedColoring (levelReflectionCompatible_reflected hc) = c := by
  apply Subtype.ext
  exact regionLevelReflect_regionLevelReflect R p c.1

lemma regionLevelReflect_comp_of_outside {V : Type*} [Fintype V]
    {R : Finset V} {p : ZMod 3} {ι : Type*}
    (f : ι → V) (hf : ∀ i, f i ∉ R) (c : V → ZMod 3) :
    regionLevelReflect R p c ∘ f = c ∘ f := by
  funext i
  exact regionLevelReflect_of_not_mem (hf i)

/-- A global function which reflects compatible colourings and fixes all
others.  On a compatible extension fiber its first branch is always used. -/
def levelReflectionOrSelf (M : FiniteColoringModel V) (R : Finset V)
    (p : ZMod 3) (c: Coloring M) : Coloring M :=
  if hc : LevelReflectionCompatible M R p c then levelReflectedColoring hc else c

lemma levelReflectionOrSelf_of_compatible {M : FiniteColoringModel V}
    {R : Finset V} {p : ZMod 3} {c : Coloring M}
    (hc : LevelReflectionCompatible M R p c) :
    levelReflectionOrSelf M R p c = levelReflectedColoring hc := dif_pos hc

lemma levelReflectionOrSelf_of_not_compatible {M : FiniteColoringModel V}
    {R : Finset V} {p : ZMod 3} {c : Coloring M}
    (hc : ¬ LevelReflectionCompatible M R p c) :
    levelReflectionOrSelf M R p c = c := dif_neg hc

lemma levelReflectionOrSelf_involution (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (c : Coloring M) :
    levelReflectionOrSelf M R p (levelReflectionOrSelf M R p c) = c := by
  by_cases hc : LevelReflectionCompatible M R p c
  · rw [levelReflectionOrSelf_of_compatible hc,
      levelReflectionOrSelf_of_compatible (levelReflectionCompatible_reflected hc),
      levelReflectedColoring_reflected]
  · rw [levelReflectionOrSelf_of_not_compatible hc,
      levelReflectionOrSelf_of_not_compatible hc]

/-- The actual involution, packaged as an equivalence of proper colourings. -/
def levelColoringReflectionEquiv (M : FiniteColoringModel V) (R : Finset V)
    (p : ZMod 3) : Coloring M ≃ Coloring M where
  toFun := levelReflectionOrSelf M R p
  invFun := levelReflectionOrSelf M R p
  left_inv := levelReflectionOrSelf_involution M R p
  right_inv := levelReflectionOrSelf_involution M R p

/-- Affine reflection reverses every directed increment between distinct
colours, independently of the pivot.  This is a kernel-checked `ZMod 3`
finite calculation, not a numerical decision procedure. -/
lemma colorIncrement_regionLevelReflect_of_ne {p a b : ZMod 3} (hab : a ≠ b) :
    SquareIce.colorIncrement (2 * p - a) (2 * p - b) =
      -SquareIce.colorIncrement a b := by
  revert a b p
  decide

lemma pathHeightFrom_regionLevelReflect {M : FiniteColoringModel V}
    {R : Finset V} {p : ZMod 3} {c : Coloring M}
    (v : V) (q : List V) (hp : AdjacentFrom M v q)
    (hinside : ∀ x ∈ v :: q, x ∈ R) :
    pathHeightFrom (regionLevelReflect R p c.1) v q =
      -pathHeightFrom c.1 v q := by
  induction q generalizing v with
  | nil => simp [pathHeightFrom]
  | cons w q ih =>
      simp only [AdjacentFrom] at hp
      have hv : v ∈ R := hinside v (List.mem_cons_self ..)
      have hw : w ∈ R := hinside w (List.mem_cons_of_mem v (List.mem_cons_self ..))
      have htail : ∀ x ∈ w :: q, x ∈ R := by
        intro x hx
        exact hinside x (List.mem_cons_of_mem v hx)
      simp only [pathHeightFrom, regionLevelReflect_of_mem hv,
        regionLevelReflect_of_mem hw,
        colorIncrement_regionLevelReflect_of_ne (c.2.1 v w hp.1)]
      rw [ih w hp.2 htail]
      ring

lemma pathHeightSign_levelReflected {M : FiniteColoringModel V}
    {R : Finset V} {p : ZMod 3} {c : Coloring M}
    (hc : LevelReflectionCompatible M R p c) (v : V) (q : List V)
    (hp : AdjacentFrom M v q) (hinside : ∀ x ∈ v :: q, x ∈ R)
    (hnonzero : pathHeightFrom c.1 v q ≠ 0) :
    pathHeightSign v q (levelReflectedColoring hc) = !pathHeightSign v q c := by
  have hval : pathHeightFrom (levelReflectedColoring hc).1 v q =
      -pathHeightFrom c.1 v q := pathHeightFrom_regionLevelReflect v q hp hinside
  by_cases hpos : 0 < pathHeightFrom c.1 v q
  · have hn : ¬ 0 < pathHeightFrom (levelReflectedColoring hc).1 v q := by
      rw [hval]
      omega
    simp [pathHeightSign, hpos, hn]
  · have hn : 0 < pathHeightFrom (levelReflectedColoring hc).1 v q := by
      rw [hval]
      omega
    simp [pathHeightSign, hpos, hn]

end

end

end SquareIce.RaySpinka

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance levelFiberPropDecidable2 (p : Prop) : Decidable p := Classical.propDecidable p

/-- Mapping a finite uniform PMF by a self-equivalence leaves it unchanged. -/
lemma uniformOfFintype_map_equiv {α : Type*} [Fintype α] [Nonempty α]
    (e : α ≃ α) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  classical
  apply PMF.ext
  intro b
  rw [PMF.map_apply]
  rw [tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := by
      intro h
      apply ha
      apply e.injective
      simpa using h.symm
    simp [hne]

variable {V K : Type*} [Fintype V] [Fintype K]

/-- The full finite fiber of extensions which are compatible with reflection
about level `p`.  Compatibility is part of the carrier, not an extra theorem
hypothesis supplied separately for each configuration. -/
def LevelExtension (M : FiniteColoringModel V) (R : Finset V) (p : ZMod 3)
    (ι : K → V) (f : K → ZMod 3) :=
  {c : Extension M ι f // LevelReflectionCompatible M R p c.1}

noncomputable instance levelExtensionFintype (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (f : K → ZMod 3) :
    Fintype (LevelExtension M R p ι f) := by
  classical
  exact Subtype.fintype _

noncomputable instance levelExtensionDecidableEq (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (f : K → ZMod 3) :
    DecidableEq (LevelExtension M R p ι f) := by
  classical
  infer_instance

/-- Exact-level reflection on the complete compatible extension fiber. -/
def levelExtensionReflection (M : FiniteColoringModel V) (R : Finset V)
    (p : ZMod 3) (ι : K → V) (f : K → ZMod 3)
    (houtside : ∀ k, ι k ∉ R) : LevelExtension M R p ι f ≃ LevelExtension M R p ι f where
  toFun c := ⟨⟨levelReflectedColoring c.2, by
    change regionLevelReflect R p c.1.1.1 ∘ ι = f
    exact (regionLevelReflect_comp_of_outside ι houtside c.1.1.1).trans c.1.2⟩,
    levelReflectionCompatible_reflected c.2⟩
  invFun c := ⟨⟨levelReflectedColoring c.2, by
    change regionLevelReflect R p c.1.1.1 ∘ ι = f
    exact (regionLevelReflect_comp_of_outside ι houtside c.1.1.1).trans c.1.2⟩,
    levelReflectionCompatible_reflected c.2⟩
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact regionLevelReflect_regionLevelReflect R p c.1.1.1
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact regionLevelReflect_regionLevelReflect R p c.1.1.1

/-- Normalized uniform law on the exact compatible extension carrier. -/
noncomputable def levelExtensionUniformLaw (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (f : K → ZMod 3)
    [Nonempty (LevelExtension M R p ι f)] : PMF (LevelExtension M R p ι f) :=
  PMF.uniformOfFintype _

lemma levelExtensionUniformLaw_apply (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (f : K → ZMod 3)
    [Nonempty (LevelExtension M R p ι f)] (c : LevelExtension M R p ι f) :
    levelExtensionUniformLaw M R p ι f c =
      (Fintype.card (LevelExtension M R p ι f) : ℝ≥0∞)⁻¹ :=
  PMF.uniformOfFintype_apply c

/-- The literal normalized finite fiber law, not merely an expectation, is
preserved by exact-level regional reflection. -/
theorem levelExtensionUniformLaw_map_reflection (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (f : K → ZMod 3)
    [Nonempty (LevelExtension M R p ι f)] (houtside : ∀ k, ι k ∉ R) :
    (levelExtensionUniformLaw M R p ι f).map
      (levelExtensionReflection M R p ι f houtside) =
        levelExtensionUniformLaw M R p ι f := by
  exact uniformOfFintype_map_equiv (levelExtensionReflection M R p ι f houtside)

/-- The compatible fiber law pushed forward to the original proper-colouring
sample space. -/
noncomputable def levelFiberLaw (M : FiniteColoringModel V) (R : Finset V)
    (p : ZMod 3) (ι : K → V) (f : K → ZMod 3)
    [Nonempty (LevelExtension M R p ι f)] : PMF (Coloring M) :=
  (levelExtensionUniformLaw M R p ι f).map (fun c => c.1.1)

/-- Pushforward to `Coloring M` retains exact PMF invariance under the actual
proper-colouring reflection (with incompatible colourings fixed). -/
theorem levelFiberLaw_map_reflection (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (f : K → ZMod 3)
    [Nonempty (LevelExtension M R p ι f)] (houtside : ∀ k, ι k ∉ R) :
    (levelFiberLaw M R p ι f).map (levelReflectionOrSelf M R p) =
      levelFiberLaw M R p ι f := by
  let e := levelExtensionReflection M R p ι f houtside
  let val : LevelExtension M R p ι f → Coloring M := fun c => c.1.1
  have hcomp : levelReflectionOrSelf M R p ∘ val = val ∘ e := by
    funext c
    exact levelReflectionOrSelf_of_compatible c.2
  change PMF.map (levelReflectionOrSelf M R p) (PMF.map val
    (levelExtensionUniformLaw M R p ι f)) = PMF.map val
      (levelExtensionUniformLaw M R p ι f)
  calc
    _ = PMF.map (levelReflectionOrSelf M R p ∘ val)
        (levelExtensionUniformLaw M R p ι f) := PMF.map_comp _ _ _
    _ = PMF.map (val ∘ e) (levelExtensionUniformLaw M R p ι f) := by rw [hcomp]
    _ = PMF.map val (PMF.map e (levelExtensionUniformLaw M R p ι f)) :=
      (PMF.map_comp _ _ _).symm
    _ = _ := by rw [levelExtensionUniformLaw_map_reflection]

/-- Reflection flips an inside path sign on every member of the compatible
fiber; no nonzero path lift is changed to zero. -/
lemma levelExtensionReflection_sign {V K : Type*} [Fintype V] [Fintype K]
    (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (f : K → ZMod 3)
    (houtside : ∀ k, ι k ∉ R) (v : V) (q : List V)
    (hp : AdjacentFrom M v q) (hinside : ∀ x ∈ v :: q, x ∈ R)
    (c : LevelExtension M R p ι f)
    (hnonzero : pathHeightFrom c.1.1.1 v q ≠ 0) :
    pathHeightSign v q (levelExtensionReflection M R p ι f houtside c).1.1 =
      !pathHeightSign v q c.1.1 := by
  exact pathHeightSign_levelReflected c.2 v q hp hinside hnonzero

/-- Conditional on the entire compatible finite fiber, the positive inside
path sign has probability exactly one half under the normalized uniform law. -/
theorem levelExtension_sign_average_true (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (f : K → ZMod 3)
    [Nonempty (LevelExtension M R p ι f)]
    (houtside : ∀ k, ι k ∉ R) (v : V) (q : List V)
    (hp : AdjacentFrom M v q) (hinside : ∀ x ∈ v :: q, x ∈ R)
    (hnonzero : ∀ c : LevelExtension M R p ι f,
      pathHeightFrom c.1.1.1 v q ≠ 0) :
    (𝔼 c : LevelExtension M R p ι f,
      if pathHeightSign v q c.1.1 then (1 : ℝ) else 0) = 1 / 2 := by
  exact fair_sign_average_true
    (fun c : LevelExtension M R p ι f => pathHeightSign v q c.1.1)
    (levelExtensionReflection M R p ι f houtside)
    (fun c => levelExtensionReflection_sign M R p ι f houtside v q hp hinside c
      (hnonzero c))

end

end SquareIce.RaySpinka

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance levelFiberPropDecidable3 (p : Prop) : Decidable p := Classical.propDecidable p

variable {V K : Type*} [Fintype V] [Fintype K]

/-- Exact-level reflection on an ordinary observed-pattern extension fiber,
when compatibility has been checked for every extension. -/
def levelRegionReflection (M : FiniteColoringModel V) (R : Finset V)
    (p : ZMod 3) (ι : K → V) (f : FeasiblePattern M ι)
    (hcompatible : ∀ c : Extension M ι f.1, LevelReflectionCompatible M R p c.1)
    (houtside : ∀ k, ι k ∉ R) : Extension M ι f.1 ≃ Extension M ι f.1 where
  toFun c := ⟨levelReflectedColoring (hcompatible c), by
    change regionLevelReflect R p c.1.1 ∘ ι = f.1
    exact (regionLevelReflect_comp_of_outside ι houtside c.1.1).trans c.2⟩
  invFun c := ⟨levelReflectedColoring (hcompatible c), by
    change regionLevelReflect R p c.1.1 ∘ ι = f.1
    exact (regionLevelReflect_comp_of_outside ι houtside c.1.1).trans c.2⟩
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact regionLevelReflect_regionLevelReflect R p c.1.1
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact regionLevelReflect_regionLevelReflect R p c.1.1

@[simp] lemma levelRegionReflection_apply_val {V K : Type*} [Fintype V] [Fintype K]
    (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (f : FeasiblePattern M ι)
    (hcompatible : ∀ c : Extension M ι f.1, LevelReflectionCompatible M R p c.1)
    (houtside : ∀ k, ι k ∉ R) (c : Extension M ι f.1) :
    (levelRegionReflection M R p ι f hcompatible houtside c).1.1 =
      regionLevelReflect R p c.1.1 := rfl

/-- The concrete path sign equipped with reflection about an arbitrary exact
level.  This covers essential levels not divisible by three as well. -/
def levelRegionHeightExplorationSign (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (v : V) (q : List V)
    (hcompatible : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      LevelReflectionCompatible M R p c.1)
    (houtside : ∀ k, ι k ∉ R) (hp : AdjacentFrom M v q)
    (hinside : ∀ x ∈ v :: q, x ∈ R)
    (hnonzero : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      pathHeightFrom c.1.1 v q ≠ 0) : ExplorationSign M ι where
  sign := pathHeightSign v q
  reflect f := levelRegionReflection M R p ι f (hcompatible f) houtside
  sign_reflect f c := pathHeightSign_levelReflected (hcompatible f c) v q hp hinside
    (hnonzero f c)

/-- Exact conditional probability under the existing uniform resampling PMF
on `Coloring M`: an essential inside path has positive lift with chance `1/2`. -/
theorem levelRegion_pathSign_fiber_probability_true (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (v : V) (q : List V)
    (hcompatible : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      LevelReflectionCompatible M R p c.1)
    (houtside : ∀ k, ι k ∉ R) (hp : AdjacentFrom M v q)
    (hinside : ∀ x ∈ v :: q, x ∈ R)
    (hnonzero : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      pathHeightFrom c.1.1 v q ≠ 0) (f : FeasiblePattern M ι) :
    Coupling.expect (fiberResamplingLaw M ι f)
      (fun c => if pathHeightSign v q c then (1 : ℝ) else 0) = 1 / 2 := by
  let : Nonempty (Extension M ι f.1) := f.2
  have hcomp := Coupling.expect_comp_of_map
    (PMF.uniformOfFintype (Extension M ι f.1)) (fiberResamplingLaw M ι f)
    (fun e : Extension M ι f.1 => (e.1 : Coloring M)) (by rfl)
    (fun c => if pathHeightSign v q c then (1 : ℝ) else 0)
  calc
    Coupling.expect (fiberResamplingLaw M ι f)
        (fun c => if pathHeightSign v q c then (1 : ℝ) else 0) =
        Coupling.expect (PMF.uniformOfFintype (Extension M ι f.1))
          (fun e => if pathHeightSign v q e.1 then (1 : ℝ) else 0) := hcomp.symm
    _ = 𝔼 e : Extension M ι f.1,
        if pathHeightSign v q e.1 then (1 : ℝ) else 0 := expect_uniformOfFintype _
    _ = 1 / 2 := fair_sign_average_true
      (fun c : Extension M ι f.1 => pathHeightSign v q c.1)
      (levelRegionReflection M R p ι f (hcompatible f) houtside)
      (fun c => pathHeightSign_levelReflected (hcompatible f c) v q hp hinside
        (hnonzero f c))

/-- Instantiate the existing essential-history interface at arbitrary level.
The `trace_reflect` argument is exactly the outstanding geometric covariance
gate; it is not inferred from the finite-fiber involution. -/
def levelRegionEssentialExplorationSign (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (B : Finset (ℤ × ℤ))
    (v : V) (q : List V)
    (hcompatible : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      LevelReflectionCompatible M R p c.1)
    (houtside : ∀ k, ι k ∉ R) (hp : AdjacentFrom M v q)
    (hinside : ∀ x ∈ v :: q, x ∈ R)
    (hincrement : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      |pathHeightFrom c.1.1 v q| = 2)
    (trace : Coloring M → List (Finset (ℤ × ℤ)))
    (trace_nested : ∀ c, NestedDomainChain (trace c))
    (trace_reflect : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      trace ((levelRegionReflection M R p ι f (hcompatible f) houtside c)).1 =
        trace c.1) : EssentialExplorationSign M ι B where
  toExplorationSign := levelRegionHeightExplorationSign M R p ι v q hcompatible
    houtside hp hinside (fun f c => by
      have habs := hincrement f c
      intro hz
      rw [hz, abs_zero] at habs
      norm_num at habs)
  trace := trace
  trace_nested := trace_nested
  trace_reflect := trace_reflect

/-- The resulting exact finite conditional history/sign factorization.  All
inside/outside counts and first-inside indices read from the supplied nested
trace may occur in `G`; no stopped multistep factorization is claimed. -/
theorem levelRegion_essential_history_factorization (M : FiniteColoringModel V)
    (R : Finset V) (p : ZMod 3) (ι : K → V) (B : Finset (ℤ × ℤ))
    (v : V) (q : List V)
    (hcompatible : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      LevelReflectionCompatible M R p c.1)
    (houtside : ∀ k, ι k ∉ R) (hp : AdjacentFrom M v q)
    (hinside : ∀ x ∈ v :: q, x ∈ R)
    (hincrement : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      |pathHeightFrom c.1.1 v q| = 2)
    (trace : Coloring M → List (Finset (ℤ × ℤ)))
    (trace_nested : ∀ c, NestedDomainChain (trace c))
    (trace_reflect : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      trace ((levelRegionReflection M R p ι f (hcompatible f) houtside c)).1 =
        trace c.1)
    (f : FeasiblePattern M ι) (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (𝔼 c : Extension M ι f.1,
      G ((levelRegionEssentialExplorationSign M R p ι B v q hcompatible houtside
        hp hinside hincrement trace trace_nested trace_reflect).history c.1) *
          F (pathHeightSign v q c.1)) =
      (𝔼 c : Extension M ι f.1,
        G ((levelRegionEssentialExplorationSign M R p ι B v q hcompatible houtside
          hp hinside hincrement trace trace_nested trace_reflect).history c.1)) *
        ((F false + F true) / 2) := by
  let : Nonempty (Extension M ι f.1) := f.2
  exact (levelRegionEssentialExplorationSign M R p ι B v q hcompatible houtside
    hp hinside hincrement trace trace_nested trace_reflect).fiber_expect_history_mul_sign
      f G F

end

end SquareIce.RaySpinka
