import SquareIce.Probability.RaySpinkaConcreteFibers

/-!
# Finite Ray--Spinka exploration kernels

For a finite proper-colouring model, this module identifies the law of an
observed region and the exact uniform law on each of its extension fibers.
Revealing a region and then resampling uniformly from the revealed fiber thus
preserves the original uniform law.  This is the deterministic-region domain
Markov disintegration used by the Ray--Spinka exploration.

We also define the actual enclosed dyadic exponent for finite subsets of the
square lattice.  It is monotone under reverse inclusion of the unexplored
regions, and its natural subtraction is the exact radius decrement.

No level-loop tail estimate, absolute-height comparison, or scale-uniform
success probability is asserted here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

variable {V K : Type*} [Fintype V] [Fintype K]

/-- Region patterns having at least one boundary-compatible extension. -/
def FeasiblePattern (M : FiniteColoringModel V) (ι : K → V) :=
  {f : K → ZMod 3 // Nonempty (Extension M ι f)}

noncomputable instance feasiblePatternFintype (M : FiniteColoringModel V)
    (ι : K → V) : Fintype (FeasiblePattern M ι) := by
  classical
  exact Subtype.fintype _

noncomputable instance feasiblePatternDecidableEq (M : FiniteColoringModel V)
    (ι : K → V) : DecidableEq (FeasiblePattern M ι) := by
  classical
  infer_instance

/-- The feasible pattern observed in a colouring. -/
def observedPattern (M : FiniteColoringModel V) (ι : K → V)
    (c : Coloring M) : FeasiblePattern M ι :=
  ⟨restrict ι c.1, ⟨⟨c, rfl⟩⟩⟩

/-- The exact law of the observed pattern under a nonempty uniform law. -/
noncomputable def observedPatternLaw (M : FiniteColoringModel V) (ι : K → V)
    [Nonempty (Coloring M)] : PMF (FeasiblePattern M ι) :=
  (PMF.uniformOfFintype (Coloring M)).map (observedPattern M ι)

/-- Uniform resampling from the extension fiber determined by a feasible
observed pattern. -/
noncomputable def fiberResamplingLaw (M : FiniteColoringModel V) (ι : K → V)
    (f : FeasiblePattern M ι) : PMF (Coloring M) := by
  let _ : Nonempty (Extension M ι f.1) := f.2
  exact (PMF.uniformOfFintype (Extension M ι f.1)).map
    (fun e : Extension M ι f.1 => (e.1 : Coloring M))

/-- Reveal the observed pattern and then resample its extension fiber. -/
noncomputable def explorationResamplingLaw (M : FiniteColoringModel V) (ι : K → V)
    [Nonempty (Coloring M)] : PMF (Coloring M) :=
  (observedPatternLaw M ι).bind (fiberResamplingLaw M ι)

omit [Fintype K] in
@[simp] theorem observedPattern_val (M : FiniteColoringModel V) (ι : K → V)
    (c : Coloring M) : (observedPattern M ι c).1 = restrict ι c.1 := rfl

/-- The point mass of a feasible observed pattern is exactly its extension
count divided by the total number of colourings. -/
theorem observedPatternLaw_apply (M : FiniteColoringModel V) (ι : K → V)
    [Nonempty (Coloring M)] (f : FeasiblePattern M ι) :
    observedPatternLaw M ι f =
      (Fintype.card (Extension M ι f.1) : ℝ≥0∞) / Fintype.card (Coloring M) := by
  classical
  have hpre : observedPattern M ι ⁻¹' {f} =
      (fun c : Coloring M => restrict ι c.1) ⁻¹' {f.1} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  calc
    observedPatternLaw M ι f =
        ((PMF.uniformOfFintype (Coloring M)).map
          (observedPattern M ι)).toOuterMeasure {f} :=
      (PMF.toOuterMeasure_apply_singleton _ _).symm
    _ = (PMF.uniformOfFintype (Coloring M)).toOuterMeasure
        (observedPattern M ι ⁻¹' {f}) := PMF.toOuterMeasure_map_apply _ _ _
    _ = _ := by rw [hpre, uniform_fiber_outerMeasure]

/-- Every colouring charged by a fiber-resampling law has the observed
pattern which determines that fiber. -/
theorem observedPattern_eq_of_mem_support_fiberResamplingLaw
    (M : FiniteColoringModel V) (ι : K → V) (f : FeasiblePattern M ι)
    {c : Coloring M} (hc : c ∈ (fiberResamplingLaw M ι f).support) :
    observedPattern M ι c = f := by
  classical
  let _ : Nonempty (Extension M ι f.1) := f.2
  rw [fiberResamplingLaw] at hc
  change c ∈ (PMF.map (fun e : Extension M ι f.1 => (e.1 : Coloring M))
    (PMF.uniformOfFintype (Extension M ι f.1))).support at hc
  rw [PMF.mem_support_map_iff] at hc
  obtain ⟨e, _, rfl⟩ := hc
  exact Subtype.ext e.2

/-- Exact point mass of a colouring in its own extension-fiber law. -/
theorem fiberResamplingLaw_apply_observed (M : FiniteColoringModel V)
    (ι : K → V) (c : Coloring M) :
    fiberResamplingLaw M ι (observedPattern M ι c) c =
      (Fintype.card (Extension M ι (restrict ι c.1)) : ℝ≥0∞)⁻¹ := by
  classical
  let f := observedPattern M ι c
  let _ : Nonempty (Extension M ι f.1) := f.2
  let e : Extension M ι f.1 := ⟨c, rfl⟩
  rw [fiberResamplingLaw]
  change (PMF.map (fun e : Extension M ι f.1 => (e.1 : Coloring M))
    (PMF.uniformOfFintype (Extension M ι f.1))) c = _
  rw [PMF.map_apply]
  rw [tsum_eq_single e]
  · rw [if_pos rfl]
    exact PMF.uniformOfFintype_apply e
  · intro b hb
    have hne : c ≠ b.1 := by
      intro h
      apply hb
      apply Subtype.ext
      exact h.symm
    simp [hne]

/-- Exact disintegration: reveal a region and resample its compatible
extension fiber; the resulting law is the original uniform law. -/
theorem explorationResamplingLaw_eq_uniform (M : FiniteColoringModel V)
    (ι : K → V) [Nonempty (Coloring M)] :
    explorationResamplingLaw M ι = PMF.uniformOfFintype (Coloring M) := by
  classical
  apply PMF.ext
  intro c
  rw [explorationResamplingLaw, PMF.bind_apply]
  rw [tsum_eq_single (observedPattern M ι c)]
  · rw [observedPatternLaw_apply, fiberResamplingLaw_apply_observed]
    let E := Fintype.card (Extension M ι (restrict ι c.1))
    have hEpos : 0 < E := Fintype.card_pos_iff.mpr ⟨⟨c, rfl⟩⟩
    have hE0 : (E : ℝ≥0∞) ≠ 0 := by exact_mod_cast hEpos.ne'
    have hEtop : (E : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top E
    rw [div_eq_mul_inv]
    calc
      (E : ℝ≥0∞) * (Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ * (E : ℝ≥0∞)⁻¹ =
          (Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ * ((E : ℝ≥0∞) * (E : ℝ≥0∞)⁻¹) := by
        ac_rfl
      _ = (Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hE0 hEtop, mul_one]
      _ = PMF.uniformOfFintype (Coloring M) c :=
        (PMF.uniformOfFintype_apply c).symm
  · intro f hf
    have hz : fiberResamplingLaw M ι f c = 0 := by
      by_contra hn
      have hs : c ∈ (fiberResamplingLaw M ι f).support := hn
      exact hf (observedPattern_eq_of_mem_support_fiberResamplingLaw M ι f hs).symm
    rw [hz, mul_zero]

/-- The explicit reveal-and-resample law for the actual finite
square-lattice model. -/
noncomputable def squareLatticeExplorationResamplingLaw
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (ι : K → D) : PMF (Coloring (squareLatticeModel D i j)) := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact explorationResamplingLaw (squareLatticeModel D i j) ι

/-- The actual finite square-lattice law is preserved by revealing any finite
labelled region and uniformly resampling the unrevealed extension. -/
theorem squareLatticeUniformLaw_explorationResampling
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (ι : K → D) :
    squareLatticeExplorationResamplingLaw D hij ι = squareLatticeUniformLaw D hij := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact explorationResamplingLaw_eq_uniform (squareLatticeModel D i j) ι

/-- A coupling of a compatible resampled colouring on `M` with an independent
sample on `N`.  The hidden feasible pattern is sampled with its exact observed
marginal, then the two remaining choices are independent. -/
noncomputable def exteriorIndependentCoupling {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    PMF (Coloring M × Coloring N) :=
  (observedPatternLaw M ι).bind fun f =>
    independentColoringCoupling (fiberResamplingLaw M ι f) ν

/-- Point masses of the exterior-independent exploration coupling. -/
theorem exteriorIndependentCoupling_apply {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N))
    (c : Coloring M) (d : Coloring N) :
    exteriorIndependentCoupling M N ι ν (c, d) =
      PMF.uniformOfFintype (Coloring M) c * ν d := by
  classical
  rw [exteriorIndependentCoupling, PMF.bind_apply]
  calc
    (∑' f, observedPatternLaw M ι f *
        independentColoringCoupling (fiberResamplingLaw M ι f) ν (c, d)) =
        ∑' f, (observedPatternLaw M ι f * fiberResamplingLaw M ι f c) * ν d := by
      apply tsum_congr
      intro f
      rw [independentColoringCoupling_apply, mul_assoc]
    _ = (∑' f, observedPatternLaw M ι f * fiberResamplingLaw M ι f c) * ν d :=
      ENNReal.tsum_mul_right
    _ = explorationResamplingLaw M ι c * ν d := rfl
    _ = PMF.uniformOfFintype (Coloring M) c * ν d := by
      rw [explorationResamplingLaw_eq_uniform]

/-- The whole exploration coupling is exactly the product of the original
uniform first marginal with the second law.  In particular, the new
smaller-domain sample remains independent of the other colouring. -/
theorem exteriorIndependentCoupling_eq_independent {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    exteriorIndependentCoupling M N ι ν =
      independentColoringCoupling (PMF.uniformOfFintype (Coloring M)) ν := by
  classical
  apply PMF.ext
  rintro ⟨c, d⟩
  rw [exteriorIndependentCoupling_apply, independentColoringCoupling_apply]

@[simp] theorem exteriorIndependentCoupling_fst {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    (exteriorIndependentCoupling M N ι ν).map Prod.fst =
      PMF.uniformOfFintype (Coloring M) := by
  rw [exteriorIndependentCoupling_eq_independent, independentColoringCoupling_fst]

@[simp] theorem exteriorIndependentCoupling_snd {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    (exteriorIndependentCoupling M N ι ν).map Prod.snd = ν := by
  rw [exteriorIndependentCoupling_eq_independent, independentColoringCoupling_snd]

/-- Exterior-independent exploration starting from the literal finite
square-lattice uniform law. -/
noncomputable def squareLatticeExteriorIndependentCoupling
    {W : Type*} [Fintype W] (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (N : FiniteColoringModel W) (ν : PMF (Coloring N)) (ι : K → D) :
    PMF (Coloring (squareLatticeModel D i j) × Coloring N) := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact exteriorIndependentCoupling (squareLatticeModel D i j) N ι ν

/-- The actual-law specialization has exactly the declared square-lattice
first marginal and the independent second marginal. -/
theorem squareLatticeExteriorIndependentCoupling_eq_independent
    {W : Type*} [Fintype W] (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (N : FiniteColoringModel W) (ν : PMF (Coloring N)) (ι : K → D) :
    squareLatticeExteriorIndependentCoupling D hij N ν ι =
      independentColoringCoupling (squareLatticeUniformLaw D hij) ν := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact exteriorIndependentCoupling_eq_independent (squareLatticeModel D i j) N ι ν

/-- Exact cross-factorization for an independent product of two possibly
different finite colouring laws. -/
lemma independentColoringCoupling_expect_mul {W : Type*} [Fintype W]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M)) (ν : PMF (Coloring N))
    (F : Coloring M → ℝ) (H : Coloring N → ℝ) :
    Coupling.expect (independentColoringCoupling μ ν) (fun z => F z.1 * H z.2) =
      Coupling.expect μ F * Coupling.expect ν H := by
  classical
  unfold Coupling.expect
  rw [Fintype.sum_prod_type]
  simp_rw [independentColoringCoupling_apply, ENNReal.toReal_mul]
  calc
    _ = ∑ c, ∑ d, ((μ c).toReal * F c) * ((ν d).toReal * H d) := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = (∑ c, (μ c).toReal * F c) * (∑ d, (ν d).toReal * H d) :=
      (Fintype.sum_mul_sum _ _).symm
    _ = _ := by ring

@[simp] theorem exteriorIndependentCoupling_expect_mul {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N))
    (F : Coloring M → ℝ) (H : Coloring N → ℝ) :
    Coupling.expect (exteriorIndependentCoupling M N ι ν) (fun z => F z.1 * H z.2) =
      Coupling.expect (PMF.uniformOfFintype (Coloring M)) F * Coupling.expect ν H := by
  rw [exteriorIndependentCoupling_eq_independent]
  exact independentColoringCoupling_expect_mul _ _ F H

/-- The two-actual-domain Ray--Spinka exploration coupling.  Both boundary
pairs and both finite uniform laws are literal; no independence inside either
single colouring is asserted. -/
noncomputable def squareLatticePairExplorationCoupling
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') (ι : K → D) :
    PMF (Coloring (squareLatticeModel D i j) × Coloring (squareLatticeModel E i' j')) :=
  squareLatticeExteriorIndependentCoupling D hij (squareLatticeModel E i' j')
    (squareLatticeUniformLaw E hi'j') ι

/-- The literal two-domain coupling is the product of its two original finite
uniform laws, with the first coordinate sampled through the exact
reveal-and-resample exploration kernel. -/
theorem squareLatticePairExplorationCoupling_eq_independent
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') (ι : K → D) :
    squareLatticePairExplorationCoupling D E hij hi'j' ι =
      independentColoringCoupling (squareLatticeUniformLaw D hij)
        (squareLatticeUniformLaw E hi'j') := by
  exact squareLatticeExteriorIndependentCoupling_eq_independent
    D hij (squareLatticeModel E i' j') (squareLatticeUniformLaw E hi'j') ι

/-- Regional observables of the two actual domains factor exactly under the
exploration coupling. -/
theorem squareLatticePairExplorationCoupling_expect_mul
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') (ι : K → D)
    (F : Coloring (squareLatticeModel D i j) → ℝ)
    (H : Coloring (squareLatticeModel E i' j') → ℝ) :
    Coupling.expect (squareLatticePairExplorationCoupling D E hij hi'j' ι)
        (fun z => F z.1 * H z.2) =
      Coupling.expect (squareLatticeUniformLaw D hij) F *
        Coupling.expect (squareLatticeUniformLaw E hi'j') H := by
  rw [squareLatticePairExplorationCoupling_eq_independent]
  exact independentColoringCoupling_expect_mul _ _ F H

/-- The product support is the product of the supports for the explicit
independent colouring coupling. -/
lemma mem_support_independentColoringCoupling {W : Type*} [Fintype W]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {μ : PMF (Coloring M)} {ν : PMF (Coloring N)}
    {c : Coloring M} {d : Coloring N}
    (hp : (c, d) ∈ (independentColoringCoupling μ ν).support) :
    c ∈ μ.support ∧ d ∈ ν.support := by
  change independentColoringCoupling μ ν (c, d) ≠ 0 at hp
  rw [independentColoringCoupling_apply] at hp
  constructor
  · change μ c ≠ 0
    intro hc
    exact hp (by rw [hc, zero_mul])
  · change ν d ≠ 0
    intro hd
    exact hp (by rw [hd, mul_zero])

/-- The history-valued form of `exteriorIndependentCoupling`.  The first
coordinate records the feasible pattern whose fiber is sampled. -/
noncomputable def exteriorHistoryCoupling {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    PMF (FeasiblePattern M ι × Coloring M × Coloring N) :=
  (observedPatternLaw M ι).bind fun f =>
    (independentColoringCoupling (fiberResamplingLaw M ι f) ν).map
      fun p => (f, p.1, p.2)

/-- Forgetting the recorded feasible pattern recovers exactly the
exterior-independent colouring coupling. -/
@[simp] theorem exteriorHistoryCoupling_map_forget {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    (exteriorHistoryCoupling M N ι ν).map Prod.snd =
      exteriorIndependentCoupling M N ι ν := by
  classical
  simp only [exteriorHistoryCoupling, exteriorIndependentCoupling, PMF.map_bind,
    PMF.map_comp, Function.comp_def]
  congr 1
  funext f
  change PMF.map id (independentColoringCoupling (fiberResamplingLaw M ι f) ν) = _
  exact PMF.map_id _

@[simp] theorem exteriorHistoryCoupling_fst {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    (exteriorHistoryCoupling M N ι ν).map Prod.fst = observedPatternLaw M ι := by
  classical
  simp only [exteriorHistoryCoupling, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (f : FeasiblePattern M ι) :
      PMF.map (fun _ : Coloring M × Coloring N => f)
        (independentColoringCoupling (fiberResamplingLaw M ι f) ν) = PMF.pure f := by
    convert PMF.map_const (independentColoringCoupling (fiberResamplingLaw M ι f) ν) f
    rfl
  simp_rw [hconst]
  exact PMF.bind_pure (observedPatternLaw M ι)

@[simp] theorem exteriorHistoryCoupling_snd_snd {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    (exteriorHistoryCoupling M N ι ν).map (fun x => x.2.2) = ν := by
  classical
  simp only [exteriorHistoryCoupling, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hsecond (f : FeasiblePattern M ι) :
      PMF.map (fun p : Coloring M × Coloring N => p.2)
        (independentColoringCoupling (fiberResamplingLaw M ι f) ν) = ν :=
    independentColoringCoupling_snd _ _
  simp_rw [hsecond]
  exact PMF.bind_const (observedPatternLaw M ι) ν

/-- Every charged history agrees with the restriction of its sampled
colouring: the finite exploration history is not an arbitrary external flag. -/
theorem observedPattern_eq_history_of_mem_support {W : Type*} [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W) (ι : K → V)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N))
    {x : FeasiblePattern M ι × Coloring M × Coloring N}
    (hx : x ∈ (exteriorHistoryCoupling M N ι ν).support) :
    observedPattern M ι x.2.1 = x.1 := by
  classical
  rw [exteriorHistoryCoupling, PMF.mem_support_bind_iff] at hx
  obtain ⟨f, _, hx⟩ := hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨⟨c, d⟩, hp, hx⟩ := hx
  cases hx
  have hc := (mem_support_independentColoringCoupling hp).1
  exact observedPattern_eq_of_mem_support_fiberResamplingLaw M ι f hc

/-- The closed lattice box of integer radius `r`, in the normalization of
Ray--Spinka's `Λ_r(v)`. -/
noncomputable def vertexBox (v : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (v.1 - (r : ℤ)) (v.1 + (r : ℤ))) ×ˢ
    (Finset.Icc (v.2 - (r : ℤ)) (v.2 + (r : ℤ)))

@[simp] theorem center_mem_vertexBox (v : ℤ × ℤ) (r : ℕ) :
    v ∈ vertexBox v r := by
  simp [vertexBox]

@[simp] theorem vertexBox_zero (v : ℤ × ℤ) : vertexBox v 0 = {v} := by
  classical
  ext w
  simp only [vertexBox, Nat.cast_zero, sub_zero, add_zero, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨le_antisymm h₂ h₁, le_antisymm h₄ h₃⟩
  · intro h
    have hw : w = v := Prod.ext h.1 h.2
    subst w
    exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

/-- A horizontal segment used to bound an enclosed dyadic exponent by the
cardinality of any finite enclosing domain. -/
def horizontalSegment (v : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (r + 1)).image fun k : ℕ => (v.1 + (k : ℤ), v.2)

@[simp] theorem card_horizontalSegment (v : ℤ × ℤ) (r : ℕ) :
    (horizontalSegment v r).card = r + 1 := by
  classical
  unfold horizontalSegment
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b hab
    have h := congrArg Prod.fst hab
    dsimp at h
    have h' := add_left_cancel h
    exact_mod_cast h'

lemma horizontalSegment_subset_vertexBox (v : ℤ × ℤ) (r : ℕ) :
    horizontalSegment v r ⊆ vertexBox v r := by
  classical
  intro w hw
  simp only [horizontalSegment, Finset.mem_image, Finset.mem_range] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  have hkr : k ≤ r := Nat.le_of_lt_succ hk
  have hkrZ : (k : ℤ) ≤ (r : ℤ) := by exact_mod_cast hkr
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
  constructor <;> omega

/-- Every dyadic box enclosed in `D` has exponent at most `D.card`.  This is a
finite search bound, not a probabilistic moment estimate. -/
lemma enclosed_dyadic_exponent_le_card {D : Finset (ℤ × ℤ)} {v : ℤ × ℤ}
    {s : ℕ} (hD : vertexBox v (2 ^ s) ⊆ D) : s ≤ D.card := by
  have hsub : horizontalSegment v (2 ^ s) ⊆ D :=
    (horizontalSegment_subset_vertexBox v (2 ^ s)).trans hD
  have hcard := Finset.card_le_card hsub
  rw [card_horizontalSegment] at hcard
  have hp : 2 ^ s ≤ D.card := by omega
  exact (Nat.le_of_lt (Nat.lt_two_pow_self (n := s))).trans hp

/-- The largest dyadic exponent whose box is enclosed in `D`.  The search is
bounded by the preceding cardinality lemma. -/
noncomputable def enclosedDyadicExponent (D : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : ℕ :=
  Nat.findGreatest (fun s => vertexBox v (2 ^ s) ⊆ D) D.card

/-- Every enclosed exponent is below the selected exponent. -/
lemma le_enclosedDyadicExponent {D : Finset (ℤ × ℤ)} {v : ℤ × ℤ} {s : ℕ}
    (hD : vertexBox v (2 ^ s) ⊆ D) : s ≤ enclosedDyadicExponent D v := by
  classical
  exact Nat.le_findGreatest (enclosed_dyadic_exponent_le_card hD) hD

/-- The selected exponent itself encloses its dyadic box whenever the
exponent-zero (radius-one) box is enclosed. -/
lemma vertexBox_enclosedDyadicExponent {D : Finset (ℤ × ℤ)} {v : ℤ × ℤ}
    (h0 : vertexBox v (2 ^ 0) ⊆ D) :
    vertexBox v (2 ^ enclosedDyadicExponent D v) ⊆ D := by
  classical
  unfold enclosedDyadicExponent
  refine Nat.findGreatest_spec (P := fun s => vertexBox v (2 ^ s) ⊆ D)
    (m := 0) (Nat.zero_le _) h0

/-- Reverse inclusion of unexplored domains decreases the enclosed dyadic
exponent, exactly as for the nested Ray--Spinka loops. -/
lemma enclosedDyadicExponent_mono {D E : Finset (ℤ × ℤ)} (hDE : D ⊆ E)
    (v : ℤ × ℤ) : enclosedDyadicExponent D v ≤ enclosedDyadicExponent E v := by
  classical
  apply Nat.findGreatest_mono
  · intro s hs
    exact hs.trans hDE
  · exact Finset.card_le_card hDE

/-- The exact loss of enclosed dyadic exponent along one nested exploration
step.  `old` is the larger unexplored domain. -/
noncomputable def dyadicRadiusDecrement (old new : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : ℕ :=
  enclosedDyadicExponent old v - enclosedDyadicExponent new v

lemma add_dyadicRadiusDecrement {old new : Finset (ℤ × ℤ)}
    (hnew : new ⊆ old) (v : ℤ × ℤ) :
    enclosedDyadicExponent new v + dyadicRadiusDecrement old new v =
      enclosedDyadicExponent old v := by
  exact Nat.add_sub_of_le (enclosedDyadicExponent_mono hnew v)

lemma dyadicRadiusDecrement_le {old new : Finset (ℤ × ℤ)} (v : ℤ × ℤ) :
    dyadicRadiusDecrement old new v ≤ enclosedDyadicExponent old v := by
  exact Nat.sub_le _ _

/-- The deterministic geometry in Ray--Spinka (4.8): a bounded-loss pair of
new domains, nested in the previous primed domain, with fixed dyadic aspect
ratio at the previous exponent `s`. -/
def BoundedLossGeometry (v : ℤ × ℤ) (a s : ℕ)
    (oldPrime newPrime new : Finset (ℤ × ℤ)) : Prop :=
  vertexBox v (2 ^ (s - a)) ⊆ newPrime ∧ newPrime ⊆ new ∧ new ⊆ oldPrime ∧
    ¬ vertexBox v (2 ^ (s + 1)) ⊆ oldPrime

/-- The good geometry is stable under enlarging the smallest inner domain in
(4.8), retaining the literal inclusions and non-enclosure condition. -/
lemma BoundedLossGeometry.newExponent_bounds {v : ℤ × ℤ} {a s : ℕ}
    {oldPrime newPrime new : Finset (ℤ × ℤ)}
    (h : BoundedLossGeometry v a s oldPrime newPrime new)
    (hs : enclosedDyadicExponent oldPrime v = s) :
    s - a ≤ enclosedDyadicExponent new v ∧ enclosedDyadicExponent new v ≤ s := by
  constructor
  · exact le_enclosedDyadicExponent (h.1.trans h.2.1)
  · simpa [hs] using enclosedDyadicExponent_mono h.2.2.1 v

lemma BoundedLossGeometry.decrement_le {v : ℤ × ℤ} {a s : ℕ}
    {oldPrime newPrime new : Finset (ℤ × ℤ)}
    (h : BoundedLossGeometry v a s oldPrime newPrime new)
    (hs : enclosedDyadicExponent oldPrime v = s) :
    dyadicRadiusDecrement oldPrime new v ≤ a := by
  have hb := h.newExponent_bounds hs
  unfold dyadicRadiusDecrement
  omega

lemma BoundedLossGeometry.of_newPrime_subset {v : ℤ × ℤ} {a s : ℕ}
    {oldPrime newPrime new larger : Finset (ℤ × ℤ)}
    (h : BoundedLossGeometry v a s oldPrime newPrime new)
    (hlarge : newPrime ⊆ larger) (hl : larger ⊆ new) :
    BoundedLossGeometry v a s oldPrime larger new := by
  exact ⟨h.1.trans hlarge, hl, h.2.2.1, h.2.2.2⟩

end SquareIce.RaySpinka
