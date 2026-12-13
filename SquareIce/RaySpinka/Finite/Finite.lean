import Mathlib.Probability.Distributions.Uniform
import SquareIce.HeightColoring

/-!
# Finite proper-three-colouring extension fibers and their common-interior coupling

This file proves the finite algebraic/probabilistic part of Step 3 in Section
4.2 of Ray--Spinka. On a successful region, a common interior pattern is fixed
and the two sides are sampled independently and uniformly from their
boundary-compatible extension fibers. Their restrictions to the common region
are therefore equal, while their conditional marginal laws are exactly the
uniform extension laws. No loop estimate or spatial mixing assertion is part
of this construction.

All finite types and PMF uniform laws in this file are explicit. There are no
new axioms or choices of Gibbs measures on the infinite lattice.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

/-- A finite graph together with frozen colors on a specified set of vertices. -/
structure FiniteColoringModel (V : Type*) where
  Adj : V → V → Prop
  frozen : Finset V
  boundary : V → ZMod 3

/-- Proper three-colorings compatible with all the frozen boundary values. -/
def Coloring {V : Type*} [Fintype V] (M : FiniteColoringModel V) :=
  {c : V → ZMod 3 //
    (∀ v w, M.Adj v w → c v ≠ c w) ∧ ∀ v ∈ M.frozen, c v = M.boundary v}

namespace FiniteColoringModel

variable {V W K : Type*} [Fintype V] [Fintype W] [Fintype K]

noncomputable instance coloringFintype (M : FiniteColoringModel V) :
    Fintype (Coloring M) := by
  classical
  exact Subtype.fintype _

noncomputable instance coloringDecidableEq (M : FiniteColoringModel V) :
    DecidableEq (Coloring M) := by
  classical
  infer_instance

/-- Restriction of a coloring to a labeled finite region. -/
def restrict (ι : K → V) (c : V → ZMod 3) : K → ZMod 3 := c ∘ ι

/-- All boundary-compatible extensions of one fixed interior pattern. -/
def Extension (M : FiniteColoringModel V) (ι : K → V) (f : K → ZMod 3) :=
  {c : Coloring M // restrict ι c.1 = f}

noncomputable instance extensionFintype (M : FiniteColoringModel V) (ι : K → V)
    (f : K → ZMod 3) : Fintype (Extension M ι f) := by
  classical
  exact Subtype.fintype _

noncomputable instance extensionDecidableEq (M : FiniteColoringModel V) (ι : K → V)
    (f : K → ZMod 3) : DecidableEq (Extension M ι f) := by
  classical
  infer_instance

/-- Interior patterns having at least one extension on each side. -/
def JointlyFeasible (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) :=
  {f : K → ZMod 3 // Nonempty (Extension M ι f) ∧ Nonempty (Extension N κ f)}

noncomputable instance jointlyFeasibleFintype (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W) :
    Fintype (JointlyFeasible M N ι κ) := by
  classical
  exact Subtype.fintype _

noncomputable instance jointlyFeasibleDecidableEq (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W) :
    DecidableEq (JointlyFeasible M N ι κ) := by
  classical
  infer_instance

/-- The exact fiber probability under the uniform boundary-compatible law.
The numerator is an enumeration of extensions, not an assumed Gibbs kernel. -/
theorem uniform_fiber_outerMeasure (M : FiniteColoringModel V) [Nonempty (Coloring M)]
    (ι : K → V) (f : K → ZMod 3) :
    (PMF.uniformOfFintype (Coloring M)).toOuterMeasure
        ((fun c : Coloring M => restrict ι c.1) ⁻¹' {f}) =
      (Fintype.card (Extension M ι f) : ℝ≥0∞) / Fintype.card (Coloring M) := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have hcard : Fintype.card ↥((fun c : Coloring M => restrict ι c.1) ⁻¹' {f}) =
      Fintype.card (Extension M ι f) := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun c => by simp)
  rw [hcard]

/-- Uniform law on one boundary-compatible extension fiber, viewed as a law
on all colorings of its side. -/
noncomputable def leftConditionalLawAt (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (f : JointlyFeasible M N ι κ) : PMF (Coloring M) := by
  letI : Nonempty (Extension M ι f.1) := f.2.1
  exact (PMF.uniformOfFintype (Extension M ι f.1)).map Subtype.val

/-- Uniform law on the other extension fiber. -/
noncomputable def rightConditionalLawAt (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (f : JointlyFeasible M N ι κ) : PMF (Coloring N) := by
  letI : Nonempty (Extension N κ f.1) := f.2.2
  exact (PMF.uniformOfFintype (Extension N κ f.1)).map Subtype.val

/-- Independent uniform extensions of the same successful interior pattern.
This is the finite common-interior coupling in Step 3 of Ray--Spinka §4.2. -/
noncomputable def conditionalCouplingAt (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (f : JointlyFeasible M N ι κ) : PMF (Coloring M × Coloring N) := by
  letI : Nonempty (Extension M ι f.1) := f.2.1
  letI : Nonempty (Extension N κ f.1) := f.2.2
  exact (PMF.uniformOfFintype (Extension M ι f.1)).bind fun c =>
    (PMF.uniformOfFintype (Extension N κ f.1)).map fun d => (c.1, d.1)

@[simp] theorem conditionalCouplingAt_fst (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (f : JointlyFeasible M N ι κ) :
    (conditionalCouplingAt M N ι κ f).map Prod.fst = leftConditionalLawAt M N ι κ f := by
  classical
  letI : Nonempty (Extension M ι f.1) := f.2.1
  letI : Nonempty (Extension N κ f.1) := f.2.2
  simp only [conditionalCouplingAt, leftConditionalLawAt, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  have hconst (a : Extension M ι f.1) :
      PMF.map (fun _ : Extension N κ f.1 => a.1)
        (PMF.uniformOfFintype (Extension N κ f.1)) = PMF.pure a.1 := by
    convert PMF.map_const (PMF.uniformOfFintype (Extension N κ f.1)) a.1
    rfl
  simp_rw [hconst]
  convert PMF.bind_pure_comp (fun a : Extension M ι f.1 => a.1)
    (PMF.uniformOfFintype (Extension M ι f.1)) using 1 <;> rfl

@[simp] theorem conditionalCouplingAt_snd (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (f : JointlyFeasible M N ι κ) :
    (conditionalCouplingAt M N ι κ f).map Prod.snd = rightConditionalLawAt M N ι κ f := by
  classical
  letI : Nonempty (Extension M ι f.1) := f.2.1
  letI : Nonempty (Extension N κ f.1) := f.2.2
  simp [conditionalCouplingAt, rightConditionalLawAt, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  rfl

/-- Every pair in the support of the successful-pattern coupling has literally
the same values at every labeled point of the common region. -/
theorem mem_support_conditionalCouplingAt (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (f : JointlyFeasible M N ι κ) {p : Coloring M × Coloring N}
    (hp : p ∈ (conditionalCouplingAt M N ι κ f).support) :
    restrict ι p.1.1 = restrict κ p.2.1 := by
  classical
  letI : Nonempty (Extension M ι f.1) := f.2.1
  letI : Nonempty (Extension N κ f.1) := f.2.2
  rw [conditionalCouplingAt, PMF.mem_support_bind_iff] at hp
  obtain ⟨c, hc, hp⟩ := hp
  rw [PMF.mem_support_map_iff] at hp
  obtain ⟨d, hd, rfl⟩ := hp
  exact c.2.trans d.2.symm

/-- On one successful pattern, disagreement on its common region has zero
outer measure (equivalently, zero probability for the discrete finite law). -/
theorem conditionalCouplingAt_disagreement_eq_zero (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (f : JointlyFeasible M N ι κ) :
    (conditionalCouplingAt M N ι κ f).toOuterMeasure
      {p | restrict ι p.1.1 ≠ restrict κ p.2.1} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff]
  exact Set.disjoint_left.mpr fun p hp hneq =>
    hneq (mem_support_conditionalCouplingAt M N ι κ f hp)

/-- Coupling a distribution of successful interior patterns by independent
uniform extensions on the two sides. -/
noncomputable def conditionalCoupling (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (ν : PMF (JointlyFeasible M N ι κ)) : PMF (Coloring M × Coloring N) :=
  ν.bind (conditionalCouplingAt M N ι κ)

/-- The two conditional marginal mixtures of the common-interior coupling. -/
noncomputable def leftConditionalMixture (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (ν : PMF (JointlyFeasible M N ι κ)) : PMF (Coloring M) :=
  ν.bind (leftConditionalLawAt M N ι κ)

noncomputable def rightConditionalMixture (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (ν : PMF (JointlyFeasible M N ι κ)) : PMF (Coloring N) :=
  ν.bind (rightConditionalLawAt M N ι κ)

@[simp] theorem conditionalCoupling_fst (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (ν : PMF (JointlyFeasible M N ι κ)) :
    (conditionalCoupling M N ι κ ν).map Prod.fst = leftConditionalMixture M N ι κ ν := by
  rw [conditionalCoupling, leftConditionalMixture, PMF.map_bind]
  congr 1
  funext f
  exact conditionalCouplingAt_fst M N ι κ f

@[simp] theorem conditionalCoupling_snd (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (ν : PMF (JointlyFeasible M N ι κ)) :
    (conditionalCoupling M N ι κ ν).map Prod.snd = rightConditionalMixture M N ι κ ν := by
  rw [conditionalCoupling, rightConditionalMixture, PMF.map_bind]
  congr 1
  funext f
  exact conditionalCouplingAt_snd M N ι κ f

/-- Common-region agreement is supported on every pair sampled by the mixed
coupling as well. -/
theorem mem_support_conditionalCoupling (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (ν : PMF (JointlyFeasible M N ι κ)) {p : Coloring M × Coloring N}
    (hp : p ∈ (conditionalCoupling M N ι κ ν).support) :
    restrict ι p.1.1 = restrict κ p.2.1 := by
  rw [conditionalCoupling, PMF.mem_support_bind_iff] at hp
  obtain ⟨f, hf, hp⟩ := hp
  exact mem_support_conditionalCouplingAt M N ι κ f hp

/-- The disagreement event has measure zero. This formulation needs no
measurability assumptions; for the discrete finite PMF measure it is exactly
zero probability of disagreement on the common region. -/
theorem conditionalCoupling_disagreement_eq_zero (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (ν : PMF (JointlyFeasible M N ι κ)) :
    (conditionalCoupling M N ι κ ν).toOuterMeasure
      {p | restrict ι p.1.1 ≠ restrict κ p.2.1} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff]
  exact Set.disjoint_left.mpr fun p hp hneq =>
    hneq (mem_support_conditionalCoupling M N ι κ ν hp)

end FiniteColoringModel

end SquareIce.RaySpinka


namespace SquareIce.RaySpinka

/-- West and south moves, used only in the exact internal-boundary definition. -/
def west (v : ℤ × ℤ) : ℤ × ℤ := (v.1 - 1, v.2)
def south (v : ℤ × ℤ) : ℤ × ℤ := (v.1, v.2 - 1)

/-- Ray--Spinka's parity classes on the square lattice. -/
def EvenVertex (v : ℤ × ℤ) : Prop := Even (v.1 + v.2)

/-- The proper coloring which is `i` on even and `j` on odd vertices. -/
noncomputable def alternatingColor (i j : ZMod 3) (v : ℤ × ℤ) : ZMod 3 := by
  classical
  exact if EvenVertex v then i else j

lemma evenVertex_iff_not_of_adjacent {v w : ℤ × ℤ} (h : ColoringAdjacent v w) :
    EvenVertex v ↔ ¬ EvenVertex w := by
  rcases h with h | h | h | h
  · subst w
    simp [EvenVertex, east, add_comm, add_left_comm, parity_simps,
      ← Int.not_even_iff_odd] <;> tauto
  · subst v
    simp [EvenVertex, east, add_comm, add_left_comm, parity_simps,
      ← Int.not_even_iff_odd] <;> tauto
  · subst w
    simp [EvenVertex, north, parity_simps, ← Int.not_even_iff_odd] <;> tauto
  · subst v
    simp [EvenVertex, north, parity_simps, ← Int.not_even_iff_odd] <;> tauto

/-- Adjacent vertices receive different alternating colors whenever the two
prescribed parity colors are distinct. -/
theorem alternatingColor_ne_of_adjacent {i j : ZMod 3} (hij : i ≠ j)
    {v w : ℤ × ℤ} (h : ColoringAdjacent v w) :
    alternatingColor i j v ≠ alternatingColor i j w := by
  classical
  have hpar := evenVertex_iff_not_of_adjacent h
  by_cases hv : EvenVertex v
  · have hw : ¬ EvenVertex w := hpar.mp hv
    simp [alternatingColor, hv, hw, hij]
  · have hw : EvenVertex w := by
      by_contra hnw
      exact hv (hpar.mpr hnw)
    simp [alternatingColor, hv, hw, Ne.symm hij]

/-- The alternating full-plane coloring is proper in the existing square-ice
height/coloring normalization. -/
theorem isProperColoring_alternatingColor {i j : ZMod 3} (hij : i ≠ j) :
    IsProperColoring (alternatingColor i j) := by
  intro v
  exact ⟨(alternatingColor_ne_of_adjacent hij (Or.inl rfl)).symm,
    (alternatingColor_ne_of_adjacent hij (Or.inr (Or.inr (Or.inl rfl)))).symm⟩

/-- The internal vertex boundary: vertices of `D` having at least one of their
four nearest neighbors outside `D`. -/
noncomputable def internalBoundary (D : Finset (ℤ × ℤ)) : Finset D := by
  classical
  exact Finset.univ.filter fun v : D =>
    east v.1 ∉ D ∨ north v.1 ∉ D ∨ west v.1 ∉ D ∨ south v.1 ∉ D

@[simp] theorem mem_internalBoundary {D : Finset (ℤ × ℤ)} (v : D) :
    v ∈ internalBoundary D ↔
      east v.1 ∉ D ∨ north v.1 ∉ D ∨ west v.1 ∉ D ∨ south v.1 ∉ D := by
  classical
  simp [internalBoundary]

/-- The actual finite Ray--Spinka model `μ_D^{ij}`: uniform proper colorings
of `D` with colors `i,j` fixed by parity on the *internal* boundary. -/
noncomputable def squareLatticeModel (D : Finset (ℤ × ℤ)) (i j : ZMod 3) :
    FiniteColoringModel D where
  Adj v w := ColoringAdjacent v.1 w.1
  frozen := internalBoundary D
  boundary v := alternatingColor i j v.1

/-- An explicit model coloring, hence these finite configuration spaces are
nonempty for all distinct `i,j`, without any topological assumption on `D`. -/
noncomputable def alternatingSquareLatticeColoring (D : Finset (ℤ × ℤ))
    {i j : ZMod 3} (hij : i ≠ j) : Coloring (squareLatticeModel D i j) where
  val v := alternatingColor i j v.1
  property := by
    constructor
    · intro v w hvw
      exact alternatingColor_ne_of_adjacent hij hvw
    · intro v hv
      rfl

theorem squareLatticeColoringNonempty (D : Finset (ℤ × ℤ))
    {i j : ZMod 3} (hij : i ≠ j) :
    Nonempty (Coloring (squareLatticeModel D i j)) :=
  ⟨alternatingSquareLatticeColoring D hij⟩

/-- The normalized uniform finite law appearing in Ray--Spinka Theorem 3.1.
No simply-connectedness condition is needed to state or normalize this law;
that geometric condition only enters the later loop/mixing estimates. -/
noncomputable def squareLatticeUniformLaw (D : Finset (ℤ × ℤ))
    {i j : ZMod 3} (hij : i ≠ j) : PMF (Coloring (squareLatticeModel D i j)) := by
  letI := squareLatticeColoringNonempty D hij
  exact PMF.uniformOfFintype _

/-- Each point mass of the constructed finite law has its exact enumeration
normalization. -/
theorem squareLatticeUniformLaw_apply (D : Finset (ℤ × ℤ))
    {i j : ZMod 3} (hij : i ≠ j) (c : Coloring (squareLatticeModel D i j)) :
    squareLatticeUniformLaw D hij c =
      (Fintype.card (Coloring (squareLatticeModel D i j)) : ℝ≥0∞)⁻¹ := by
  letI := squareLatticeColoringNonempty D hij
  exact PMF.uniformOfFintype_apply c

/-- Restriction of a full-plane proper coloring gives a finite proper
coloring even before any frozen-boundary condition is imposed. -/
theorem proper_on_squareLattice_of_fullPlane {D : Finset (ℤ × ℤ)}
    {c : ℤ × ℤ → ZMod 3} (hc : IsProperColoring c) (v w : D)
    (hvw : ColoringAdjacent v.1 w.1) : c v.1 ≠ c w.1 :=
  (isProperColoring_iff_adjacent c).mp hc v.1 w.1 hvw

/-- The normalized height of an actual square-ice environment supplies the
finite proper-coloring observables used by the finite model. The additional
independent color at the origin and the square-ice Gibbs-limit identification
are separate probabilistic inputs, not asserted here. -/
theorem environment_normalizedHeight_proper_on_squareLattice
    {D : Finset (ℤ × ℤ)} (ω : Environment) (v w : D)
    (hvw : ColoringAdjacent v.1 w.1) :
    (normalizedHeight ω v.1 : ZMod 3) ≠ (normalizedHeight ω w.1 : ZMod 3) :=
  proper_on_squareLattice_of_fullPlane
    (environment_normalizedHeight_isProperColoring ω) v w hvw

end SquareIce.RaySpinka
