import SquareIce.RaySpinka.Exploration.AdaptiveLoop

/-!
# Reflection laws on finite Ray--Spinka exploration fibers

A color-0 loop permits the involution used by Ray--Spinka: negate colors in
its interior.  This file proves the involution directly on finite proper
colorings and transports it to explored extension fibers.  A sign flipped by
that involution is fair under the literal uniform extension law.

The observed-pattern/extended-coloring equivalence then gives an exact finite
history factorization.  No essential-loop existence assertion, loop-count
bound, or two-iteration success probability is assumed here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {V K : Type*} [Fintype V] [Fintype K]

/-- Negate colors in `R`, leaving every color outside `R` unchanged. -/
def regionNeg (R : Finset V) (c : V → ZMod 3) : V → ZMod 3 :=
  fun v => if v ∈ R then -c v else c v

@[simp] lemma regionNeg_of_mem {V : Type*} [Fintype V] {R : Finset V} {c : V → ZMod 3} {v : V}
    (hv : v ∈ R) : regionNeg R c v = -c v := by
  simp [regionNeg, hv]

@[simp] lemma regionNeg_of_not_mem {V : Type*} [Fintype V] {R : Finset V} {c : V → ZMod 3} {v : V}
    (hv : v ∉ R) : regionNeg R c v = c v := by
  simp [regionNeg, hv]

lemma regionNeg_regionNeg (R : Finset V) (c : V → ZMod 3) :
    regionNeg R (regionNeg R c) = c := by
  funext v
  by_cases hv : v ∈ R <;> simp [hv]

/-- The precise color-0 circuit condition making region negation proper.
Every edge crossing the region has its inside endpoint at color zero, and the
region contains no frozen vertex. -/
def ReflectionCompatible (M : FiniteColoringModel V) (R : Finset V)
    (c : Coloring M) : Prop :=
  Disjoint R M.frozen ∧
    (∀ v w, M.Adj v w → v ∈ R → w ∉ R → c.1 v = 0) ∧
    (∀ v w, M.Adj v w → v ∉ R → w ∈ R → c.1 w = 0)

lemma regionNeg_proper {M : FiniteColoringModel V} {R : Finset V}
    {c : Coloring M} (hc : ReflectionCompatible M R c) :
    (∀ v w, M.Adj v w → regionNeg R c.1 v ≠ regionNeg R c.1 w) ∧
      ∀ v ∈ M.frozen, regionNeg R c.1 v = M.boundary v := by
  obtain ⟨hfrozen, hout, hin⟩ := hc
  constructor
  · intro v w hvw
    by_cases hv : v ∈ R <;> by_cases hw : w ∈ R
    · have hne := neg_injective.ne (c.2.1 v w hvw)
      simpa only [regionNeg_of_mem hv, regionNeg_of_mem hw] using hne
    · have hne := c.2.1 v w hvw
      rw [hout v w hvw hv hw] at hne
      simpa only [regionNeg_of_mem hv, regionNeg_of_not_mem hw,
        hout v w hvw hv hw, neg_zero] using hne
    · have hne := c.2.1 v w hvw
      rw [hin v w hvw hv hw] at hne
      simpa only [regionNeg_of_not_mem hv, regionNeg_of_mem hw,
        hin v w hvw hv hw, neg_zero] using hne
    · simpa only [regionNeg_of_not_mem hv, regionNeg_of_not_mem hw] using
        c.2.1 v w hvw
  · intro v hv
    have hvR : v ∉ R := by
      intro hvR
      exact (Finset.disjoint_left.mp hfrozen hvR) hv
    rw [regionNeg_of_not_mem hvR]
    exact c.2.2 v hv

/-- Reflection of a compatible finite coloring, packaged with its proof. -/
def reflectedColoring {M : FiniteColoringModel V} {R : Finset V}
    {c : Coloring M} (hc : ReflectionCompatible M R c) : Coloring M :=
  ⟨regionNeg R c.1, regionNeg_proper hc⟩

@[simp] lemma reflectedColoring_apply_of_mem {M : FiniteColoringModel V}
    {R : Finset V} {c : Coloring M} (hc : ReflectionCompatible M R c)
    {v : V} (hv : v ∈ R) : (reflectedColoring hc).1 v = -c.1 v := by
  change regionNeg R c.1 v = -c.1 v
  exact regionNeg_of_mem hv

@[simp] lemma reflectedColoring_apply_of_not_mem {M : FiniteColoringModel V}
    {R : Finset V} {c : Coloring M} (hc : ReflectionCompatible M R c)
    {v : V} (hv : v ∉ R) : (reflectedColoring hc).1 v = c.1 v := by
  change regionNeg R c.1 v = c.1 v
  exact regionNeg_of_not_mem hv

lemma reflectionCompatible_reflected {M : FiniteColoringModel V} {R : Finset V}
    {c : Coloring M} (hc : ReflectionCompatible M R c) :
    ReflectionCompatible M R (reflectedColoring hc) := by
  obtain ⟨hfrozen, hout, hin⟩ := hc
  refine ⟨hfrozen, ?_, ?_⟩
  · intro v w hvw hv hw
    change regionNeg R c.1 v = 0
    rw [regionNeg_of_mem hv, hout v w hvw hv hw, neg_zero]
  · intro v w hvw hv hw
    change regionNeg R c.1 w = 0
    rw [regionNeg_of_mem hw, hin v w hvw hv hw, neg_zero]

@[simp] lemma reflectedColoring_reflected {M : FiniteColoringModel V}
    {R : Finset V} {c : Coloring M} (hc : ReflectionCompatible M R c) :
    reflectedColoring (reflectionCompatible_reflected hc) = c := by
  apply Subtype.ext
  exact regionNeg_regionNeg R c.1

/-- Reflection fixes any finite function depending only on values outside `R`. -/
lemma regionNeg_comp_of_outside {R : Finset V} {ι : Type*}
    (f : ι → V) (hf : ∀ i, f i ∉ R) (c : V → ZMod 3) :
    regionNeg R c ∘ f = c ∘ f := by
  funext i
  exact regionNeg_of_not_mem (hf i)

/-- Negation reverses every directed increment between distinct colors. -/
lemma colorIncrement_neg_of_ne {a b : ZMod 3} (hab : a ≠ b) :
    SquareIce.colorIncrement (-a) (-b) = -SquareIce.colorIncrement a b := by
  revert a b
  decide

/-- End vertex of a finite directed path written as its start and following
vertices. -/
def pathEnd (v : V) : List V → V
  | [] => v
  | w :: p => pathEnd w p

/-- Adjacency of every edge in a finite directed path. -/
def AdjacentFrom (M : FiniteColoringModel V) (v : V) : List V → Prop
  | [] => True
  | w :: p => M.Adj v w ∧ AdjacentFrom M w p

/-- The integer height along a finite path, computed from the actual proper
coloring increments. -/
def pathHeightFrom (c : V → ZMod 3) (v : V) : List V → ℤ
  | [] => 0
  | w :: p => SquareIce.colorIncrement (c v) (c w) + pathHeightFrom c w p

@[simp] lemma pathHeightFrom_nil {V : Type*} [Fintype V] (c : V → ZMod 3) (v : V) :
    pathHeightFrom c v [] = 0 := rfl

/-- The path lift has exactly the endpoint color difference modulo three. -/
lemma pathHeightFrom_cast {M : FiniteColoringModel V} {c : Coloring M}
    {v : V} {p : List V} (hp : AdjacentFrom M v p) :
    ((pathHeightFrom c.1 v p : ℤ) : ZMod 3) =
      c.1 (pathEnd v p) - c.1 v := by
  induction p generalizing v with
  | nil => simp [pathHeightFrom, pathEnd]
  | cons w p ih =>
      simp only [AdjacentFrom] at hp
      simp only [pathHeightFrom, pathEnd, Int.cast_add]
      rw [SquareIce.colorIncrement_cast _ _ (c.2.1 v w hp.1), ih hp.2]
      abel

/-- Region negation reverses the whole finite path lift along edges of a
proper coloring. -/
lemma pathHeightFrom_regionNeg {M : FiniteColoringModel V} {c : Coloring M}
    (R : Finset V) (v : V) (p : List V) (hp : AdjacentFrom M v p)
    (hinside : ∀ x ∈ v :: p, x ∈ R) :
    pathHeightFrom (regionNeg R c.1) v p = -pathHeightFrom c.1 v p := by
  induction p generalizing v with
  | nil => simp [pathHeightFrom]
  | cons w p ih =>
      simp only [AdjacentFrom] at hp
      have hv : v ∈ R := hinside v (List.mem_cons_self ..)
      have hw : w ∈ R := hinside w (List.mem_cons_of_mem v (List.mem_cons_self ..))
      have htail : ∀ x ∈ w :: p, x ∈ R := by
        intro x hx
        exact hinside x (List.mem_cons_of_mem v hx)
      simp only [pathHeightFrom, regionNeg_of_mem hv, regionNeg_of_mem hw,
        colorIncrement_neg_of_ne (c.2.1 v w hp.1)]
      rw [ih w hp.2 htail]
      ring

/-- The strict sign of the integer height at the end of a finite path. -/
def pathHeightSign {M : FiniteColoringModel V} (v : V) (p : List V)
    (c : Coloring M) : Bool :=
  if 0 < pathHeightFrom c.1 v p then true else false

/-- On a nonzero next-level fiber, reflection flips the concrete path-height
sign.  Essential-loop fibers satisfy the nonzero hypothesis by their `±2`
increment definition; that geometric production is a separate input. -/
lemma pathHeightSign_reflected {M : FiniteColoringModel V} {R : Finset V}
    {c : Coloring M} (hc : ReflectionCompatible M R c) (v : V) (p : List V)
    (hp : AdjacentFrom M v p) (hinside : ∀ x ∈ v :: p, x ∈ R)
    (hnonzero : pathHeightFrom c.1 v p ≠ 0) :
    pathHeightSign v p (reflectedColoring hc) = !pathHeightSign v p c := by
  have hval : pathHeightFrom (reflectedColoring hc).1 v p =
      -pathHeightFrom c.1 v p := pathHeightFrom_regionNeg R v p hp hinside
  by_cases hp : 0 < pathHeightFrom c.1 v p
  · have hn : ¬ 0 < pathHeightFrom (reflectedColoring hc).1 v p := by
      rw [hval]
      omega
    simp [pathHeightSign, hp, hn]
  · have hn : 0 < pathHeightFrom (reflectedColoring hc).1 v p := by
      rw [hval]
      omega
    simp [pathHeightSign, hp, hn]

/-- A sign observable on an explored coloring. -/
structure ExplorationSign (M : FiniteColoringModel V) (ι : K → V) where
  sign : Coloring M → Bool
  /-- A reflection on every observed-pattern extension fiber. -/
  reflect : ∀ f : FeasiblePattern M ι, Extension M ι f.1 ≃ Extension M ι f.1
  /-- Reflection flips the sign and leaves the observed extension fiber intact. -/
  sign_reflect : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
    sign (reflect f c).1 = !sign c.1

/-- The concrete color-0 region reflection on one extension fiber. -/
def regionReflection (M : FiniteColoringModel V) (R : Finset V) (ι : K → V)
    (f : FeasiblePattern M ι)
    (hcompatible : ∀ c : Extension M ι f.1, ReflectionCompatible M R c.1)
    (houtside : ∀ k, ι k ∉ R) : Extension M ι f.1 ≃ Extension M ι f.1 where
  toFun c := ⟨reflectedColoring (hcompatible c), by
    change regionNeg R c.1.1 ∘ ι = f.1
    exact (regionNeg_comp_of_outside ι houtside c.1.1).trans c.2⟩
  invFun c := ⟨reflectedColoring (hcompatible c), by
    change regionNeg R c.1.1 ∘ ι = f.1
    exact (regionNeg_comp_of_outside ι houtside c.1.1).trans c.2⟩
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact regionNeg_regionNeg R c.1.1
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact regionNeg_regionNeg R c.1.1

@[simp] lemma regionReflection_apply_val {V K : Type*} [Fintype V] [Fintype K]
    (M : FiniteColoringModel V)
    (R : Finset V) (ι : K → V) (f : FeasiblePattern M ι)
    (hcompatible : ∀ c : Extension M ι f.1, ReflectionCompatible M R c.1)
    (houtside : ∀ k, ι k ∉ R) (c : Extension M ι f.1) :
    (regionReflection M R ι f hcompatible houtside c).1.1 =
      regionNeg R c.1.1 := rfl

/-- The concrete path-height sign equipped with the color-0 region reflection.
Only the essential-loop fact that the path lift is nonzero remains as data. -/
def regionHeightExplorationSign (M : FiniteColoringModel V) (R : Finset V)
    (ι : K → V) (v : V) (p : List V)
    (hcompatible : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      ReflectionCompatible M R c.1)
    (houtside : ∀ k, ι k ∉ R) (hp : AdjacentFrom M v p)
    (hinside : ∀ x ∈ v :: p, x ∈ R)
    (hnonzero : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      pathHeightFrom c.1.1 v p ≠ 0) : ExplorationSign M ι where
  sign := pathHeightSign v p
  reflect f := regionReflection M R ι f (hcompatible f) houtside
  sign_reflect f c := pathHeightSign_reflected (hcompatible f c) v p hp hinside
    (hnonzero f c)

/-- An involution flipping a Boolean observable makes every real observable
of that sign have the fair two-point average. -/
theorem fair_sign_average {α : Type*} [Fintype α] [Nonempty α]
    (sign : α → Bool) (e : α ≃ α) (hflip : ∀ x, sign (e x) = !sign x)
    (F : Bool → ℝ) :
    (𝔼 x : α, F (sign x)) = (F false + F true) / 2 := by
  have hreflect : (𝔼 x : α, F (sign (e x))) = 𝔼 x : α, F (sign x) :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  have hnot : (𝔼 x : α, F (sign x)) = 𝔼 x : α, F (!sign x) := by
    rw [← hreflect]
    apply Finset.expect_congr rfl
    intro x _hx
    rw [hflip]
  have hpoint (x : α) : F (sign x) + F (!sign x) = F false + F true := by
    cases hx : sign x <;> simp [add_comm]
  have hsum : (𝔼 x : α, F (sign x)) + (𝔼 x : α, F (!sign x)) =
      F false + F true := by
    calc
      _ = 𝔼 x : α, (F (sign x) + F (!sign x)) :=
        (Finset.expect_add_distrib Finset.univ _ _).symm
      _ = 𝔼 _x : α, (F false + F true) := by
        simp_rw [hpoint]
      _ = F false + F true := Fintype.expect_const (F false + F true)
  linarith

lemma fair_sign_average_true {α : Type*} [Fintype α] [Nonempty α]
    (sign : α → Bool) (e : α ≃ α) (hflip : ∀ x, sign (e x) = !sign x) :
    (𝔼 x : α, if sign x then (1 : ℝ) else 0) = 1 / 2 := by
  simpa using fair_sign_average sign e hflip (fun b => if b then (1 : ℝ) else 0)

lemma fair_sign_average_false {α : Type*} [Fintype α] [Nonempty α]
    (sign : α → Bool) (e : α ≃ α) (hflip : ∀ x, sign (e x) = !sign x) :
    (𝔼 x : α, if sign x then (0 : ℝ) else 1) = 1 / 2 := by
  simpa [add_comm] using
    fair_sign_average sign e hflip (fun b => if b then (0 : ℝ) else 1)

/-- Exact conditional probability of a positive path lift on any feasible
exploration fiber. -/
theorem pathHeightSign_fiber_average_true (M : FiniteColoringModel V)
    (R : Finset V) (ι : K → V) (v : V) (p : List V)
    (hcompatible : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      ReflectionCompatible M R c.1)
    (houtside : ∀ k, ι k ∉ R) (hp : AdjacentFrom M v p)
    (hinside : ∀ x ∈ v :: p, x ∈ R)
    (hnonzero : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      pathHeightFrom c.1.1 v p ≠ 0) (f : FeasiblePattern M ι) :
    (𝔼 c : Extension M ι f.1,
      if pathHeightSign v p c.1 then (1 : ℝ) else 0) = 1 / 2 := by
  let : Nonempty (Extension M ι f.1) := f.2
  exact fair_sign_average_true
    (fun c : Extension M ι f.1 => pathHeightSign v p c.1)
    (regionReflection M R ι f (hcompatible f) houtside)
    (fun c => pathHeightSign_reflected (hcompatible f c) v p hp hinside
      (hnonzero f c))

/-- `Coupling.expect` under the normalized uniform finite PMF is the ordinary
finite uniform average. -/
lemma expect_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α]
    (F : α → ℝ) :
    Coupling.expect (PMF.uniformOfFintype α) F = 𝔼 x : α, F x := by
  unfold Coupling.expect
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [PMF.uniformOfFintype_apply]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [div_eq_inv_mul, Finset.mul_sum]

namespace ExplorationSign

/-- Every observed extension fiber has exactly the fair-Boolean sign average. -/
theorem fiber_average {M : FiniteColoringModel V} {ι : K → V}
    (R : ExplorationSign M ι) (f : FeasiblePattern M ι) (F : Bool → ℝ) :
    (𝔼 c : Extension M ι f.1, F (R.sign c.1)) = (F false + F true) / 2 := by
  let : Nonempty (Extension M ι f.1) := f.2
  exact fair_sign_average (fun c : Extension M ι f.1 => R.sign c.1)
    (R.reflect f) (R.sign_reflect f) F

/-- The same fair-sign formula for the campaign's actual resampling PMF on
`Coloring M`, obtained by mapping the uniform extension fiber by `Subtype.val`. -/
theorem fiber_expect {M : FiniteColoringModel V} {ι : K → V}
    (R : ExplorationSign M ι) (f : FeasiblePattern M ι) (F : Bool → ℝ) :
    Coupling.expect (fiberResamplingLaw M ι f) (fun c => F (R.sign c)) =
      (F false + F true) / 2 := by
  let : Nonempty (Extension M ι f.1) := f.2
  have hcomp := Coupling.expect_comp_of_map
    (PMF.uniformOfFintype (Extension M ι f.1)) (fiberResamplingLaw M ι f)
    (fun e : Extension M ι f.1 => (e.1 : Coloring M)) (by rfl)
    (fun c => F (R.sign c))
  calc
    Coupling.expect (fiberResamplingLaw M ι f) (fun c => F (R.sign c)) =
        Coupling.expect (PMF.uniformOfFintype (Extension M ι f.1))
          (fun e => F (R.sign e.1)) := hcomp.symm
    _ = 𝔼 e : Extension M ι f.1, F (R.sign e.1) := expect_uniformOfFintype _
    _ = (F false + F true) / 2 := R.fiber_average f F

end ExplorationSign

/-- The concrete path-sign probability under the actual finite resampling
kernel, with its full essential-loop certificate arguments exposed. -/
theorem pathHeightSign_fiber_probability_true (M : FiniteColoringModel V)
    (ι : K → V) (R : Finset V) (v : V) (p : List V)
    (hcompatible : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      ReflectionCompatible M R c.1)
    (houtside : ∀ k, ι k ∉ R) (hp : AdjacentFrom M v p)
    (hinside : ∀ x ∈ v :: p, x ∈ R)
    (hnonzero : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      pathHeightFrom c.1.1 v p ≠ 0) (f : FeasiblePattern M ι) :
    Coupling.expect (fiberResamplingLaw M ι f)
        (fun c => if pathHeightSign v p c then (1 : ℝ) else 0) = 1 / 2 := by
  let : Nonempty (Extension M ι f.1) := f.2
  have hcomp := Coupling.expect_comp_of_map
    (PMF.uniformOfFintype (Extension M ι f.1)) (fiberResamplingLaw M ι f)
    (fun e : Extension M ι f.1 => (e.1 : Coloring M)) (by rfl)
    (fun c => if pathHeightSign v p c then (1 : ℝ) else 0)
  calc
    Coupling.expect (fiberResamplingLaw M ι f)
        (fun c => if pathHeightSign v p c then (1 : ℝ) else 0) =
        Coupling.expect (PMF.uniformOfFintype (Extension M ι f.1))
          (fun e => if pathHeightSign v p e.1 then (1 : ℝ) else 0) := hcomp.symm
    _ = 𝔼 e : Extension M ι f.1,
        if pathHeightSign v p e.1 then (1 : ℝ) else 0 := expect_uniformOfFintype _
    _ = 1 / 2 := pathHeightSign_fiber_average_true M R ι v p hcompatible
      houtside hp hinside hnonzero f

/-- The total explored-history sample space: a feasible observed pattern and
one actual coloring in that pattern's extension fiber. -/
def coloringHistoryEquiv (M : FiniteColoringModel V) (ι : K → V) :
    Coloring M ≃ (f : FeasiblePattern M ι) × Extension M ι f.1 where
  toFun c := ⟨observedPattern M ι c, ⟨c, rfl⟩⟩
  invFun x := x.2.1
  left_inv _c := rfl
  right_inv := by
    rintro ⟨f, c, hc⟩
    have hfo : observedPattern M ι c = f := Subtype.ext hc
    subst f
    rfl

/-- The uniform average of an observed-pattern observable, expanded over its
actual extension fibers. -/
lemma expect_observedPattern_eq_fiber_sum (M : FiniteColoringModel V)
    (ι : K → V) (G : FeasiblePattern M ι → ℝ) :
    (𝔼 c : Coloring M, G (observedPattern M ι c)) =
      (∑ f : FeasiblePattern M ι,
        (Fintype.card (Extension M ι f.1) : ℝ) * G f) /
        (Fintype.card (Coloring M) : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  calc
    (∑ c : Coloring M, G (observedPattern M ι c)) =
        ∑ x : (f : FeasiblePattern M ι) × Extension M ι f.1, G x.1 :=
      Fintype.sum_equiv (coloringHistoryEquiv M ι) _ _ (fun _ => rfl)
    _ = ∑ f : FeasiblePattern M ι, ∑ _c : Extension M ι f.1, G f :=
      Fintype.sum_sigma _
    _ = ∑ f : FeasiblePattern M ι,
        (Fintype.card (Extension M ι f.1) : ℝ) * G f := by
      apply Finset.sum_congr rfl
      intro f _hf
      simp

/-- The joint observed-history/sign average, before cancellation of the common
fair-Boolean factor. -/
lemma expect_observedPattern_mul_sign_eq_fiber_sum {M : FiniteColoringModel V}
    {ι : K → V} (R : ExplorationSign M ι) (G : FeasiblePattern M ι → ℝ)
    (F : Bool → ℝ) :
    (𝔼 c : Coloring M,
        G (observedPattern M ι c) * F (R.sign c)) =
      (∑ f : FeasiblePattern M ι,
        (Fintype.card (Extension M ι f.1) : ℝ) *
          (G f * ((F false + F true) / 2))) /
        (Fintype.card (Coloring M) : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  calc
    (∑ c : Coloring M, G (observedPattern M ι c) * F (R.sign c)) =
        ∑ x : (f : FeasiblePattern M ι) × Extension M ι f.1,
          G x.1 * F (R.sign x.2.1) :=
      Fintype.sum_equiv (coloringHistoryEquiv M ι) _ _ (fun _ => rfl)
    _ = ∑ f : FeasiblePattern M ι, ∑ c : Extension M ι f.1,
          G f * F (R.sign c.1) := Fintype.sum_sigma _
    _ = ∑ f : FeasiblePattern M ι,
        (Fintype.card (Extension M ι f.1) : ℝ) *
          (G f * ((F false + F true) / 2)) := by
      apply Finset.sum_congr rfl
      intro f _hf
      let : Nonempty (Extension M ι f.1) := f.2
      have havg := R.fiber_average f F
      rw [Fintype.expect_eq_sum_div_card] at havg
      have hcard : (Fintype.card (Extension M ι f.1) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos_iff.mpr f.2).ne'
      have hsum : (∑ c : Extension M ι f.1, F (R.sign c.1)) =
          ((F false + F true) / 2) *
            (Fintype.card (Extension M ι f.1) : ℝ) :=
        (div_eq_iff hcard).mp havg
      calc
        (∑ c : Extension M ι f.1, G f * F (R.sign c.1)) =
            G f * ∑ c : Extension M ι f.1, F (R.sign c.1) := by
          rw [Finset.mul_sum]
        _ = G f * (((F false + F true) / 2) *
            (Fintype.card (Extension M ι f.1) : ℝ)) := by rw [hsum]
        _ = _ := by ring

/-- **Conditional sign independence from the finite exploration history.**
For the literal uniform coloring law, every reflected sign has the same fair
average after conditioning on any feasible observed pattern.  Consequently
its product with every history observable factors exactly. -/
theorem expect_observedPattern_mul_sign {M : FiniteColoringModel V}
    {ι : K → V} (R : ExplorationSign M ι) (G : FeasiblePattern M ι → ℝ)
    (F : Bool → ℝ) :
    (𝔼 c : Coloring M,
        G (observedPattern M ι c) * F (R.sign c)) =
      (𝔼 c : Coloring M, G (observedPattern M ι c)) *
        ((F false + F true) / 2) := by
  rw [expect_observedPattern_mul_sign_eq_fiber_sum,
    expect_observedPattern_eq_fiber_sum]
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro f _hf
  ring

end
end SquareIce.RaySpinka
