import SquareIce.TorusLimit.EvenTorusFiniteBoxEntropyObstruction

set_option autoImplicit false
set_option warningAsError true

/-!
# Exact raw two-site colour cylinders on a unit edge

The independently shifted proper-colouring law has more than its cyclic colour
translation symmetry when the native ice law is reversal invariant.  Global
arrow reversal negates the normalized height, so reversing the ice environment
and negating the independent colour negates the resulting proper colouring.
The finite uniform torus laws and all their weak clusters have this symmetry.

On the actual `BoxColoring 1` cylinder observing the east edge from the origin,
properness kills the three diagonal pairs.  Signed colour translations act
transitively on the six remaining ordered pairs.  Consequently each has exact
mass `1 / 6`.  This is an unconditional finite-cylinder identification for the
unrestricted positive-even square sequence and every raw weak cluster.  It is
not a full-sequence convergence theorem or a maximal-entropy uniqueness proof.
-/

open scoped BigOperators ENNReal ProbabilityTheory Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.RawConvergence.EdgeColoring

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.ShannonEntropy
open SquareIce.RaySpinkaFiniteRectangles

noncomputable section

/-- Negation of the three colours, as an equivalence. -/
def colorNegEquiv : ZMod 3 ≃ ZMod 3 where
  toFun a := -a
  invFun a := -a
  left_inv a := neg_neg a
  right_inv a := neg_neg a

/-- The independent uniform colour is invariant under negation. -/
lemma uniformShiftMeasure_map_neg :
    Measure.map (fun a : ZMod 3 => -a) uniformShiftMeasure = uniformShiftMeasure := by
  exact uniformPmfMeasure_map_equiv colorNegEquiv

/-- Global negation of a proper three-colouring. -/
def colorNegation (c : ProperColoring) : ProperColoring where
  val v := -c.1 v
  property v := by
    constructor
    · intro h
      exact (c.2 v).1 (neg_injective h)
    · intro h
      exact (c.2 v).2 (neg_injective h)

lemma measurable_colorNegation : Measurable colorNegation := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro v
  exact (Measurable.of_discrete : Measurable (fun a : ZMod 3 => -a)).comp
    ((measurable_pi_apply v).comp measurable_subtype_coe)

/-- Negating the shifted colouring corresponds to reversing the arrows and
negating its independent colour. -/
lemma colorNegation_shiftedIceColoring (p : Environment × ZMod 3) :
    colorNegation (shiftedIceColoring p) =
      shiftedIceColoring (SquareIce.reverse p.1, -p.2) := by
  apply Subtype.ext
  funext v
  simp only [colorNegation, shiftedIceColoring, shiftProperColoring, iceColoring,
    normalizedHeightField]
  rw [SquareIce.normalizedHeight_reverse]
  push_cast
  abel

/-- Reversal invariance of the native ice law gives exact global colour-negation
invariance of its independently shifted colouring law. -/
theorem measurePreserving_colorNegation_shiftedColoringLaw
    (π : ProbabilityMeasure Environment)
    (hrev : MeasurePreserving SquareIce.reverse (π : Measure Environment)
      (π : Measure Environment)) :
    MeasurePreserving colorNegation (shiftedColoringLaw π : Measure ProperColoring)
      (shiftedColoringLaw π : Measure ProperColoring) := by
  refine ⟨measurable_colorNegation, ?_⟩
  change Measure.map colorNegation
    (Measure.map shiftedIceColoring ((π : Measure Environment).prod uniformShiftMeasure)) =
      Measure.map shiftedIceColoring ((π : Measure Environment).prod uniformShiftMeasure)
  rw [Measure.map_map measurable_colorNegation measurable_shiftedIceColoring]
  have hcomm : colorNegation ∘ shiftedIceColoring =
      shiftedIceColoring ∘ Prod.map SquareIce.reverse (fun a : ZMod 3 => -a) := by
    funext p
    exact colorNegation_shiftedIceColoring p
  rw [hcomm, ← Measure.map_map measurable_shiftedIceColoring
    (InfiniteVolume.measurable_reverse.prodMap Measurable.of_discrete)]
  have hneg : MeasurePreserving (fun a : ZMod 3 => -a)
      uniformShiftMeasure uniformShiftMeasure :=
    ⟨Measurable.of_discrete, uniformShiftMeasure_map_neg⟩
  exact congrArg (Measure.map shiftedIceColoring) (hrev.prod hneg).map_eq

/-- Negation on any finite proper-box colouring. -/
def boxColorNegation (n : ℕ) (c : BoxColoring n) : BoxColoring n where
  val v := -c.1 v
  property := by
    intro v w hvw heq
    exact c.2 hvw (neg_injective heq)

lemma boxRestriction_colorNegation (n : ℕ) (c : ProperColoring) :
    boxRestriction n (colorNegation c) = boxColorNegation n (boxRestriction n c) := by
  apply Subtype.ext
  rfl

/-- Box restriction commutes with the colour-negation symmetry. -/
lemma map_boxColorNegation (π : ProbabilityMeasure Environment) (n : ℕ)
    (hrev : MeasurePreserving SquareIce.reverse (π : Measure Environment)
      (π : Measure Environment)) :
    Measure.map (boxColorNegation n)
      (boxLaw (shiftedColoringLaw π) n : Measure (BoxColoring n)) =
      (boxLaw (shiftedColoringLaw π) n : Measure (BoxColoring n)) := by
  change Measure.map (boxColorNegation n)
    (Measure.map (boxRestriction n) (shiftedColoringLaw π : Measure ProperColoring)) = _
  rw [Measure.map_map Measurable.of_discrete (measurable_boxRestriction n)]
  have hcomm : boxColorNegation n ∘ boxRestriction n =
      boxRestriction n ∘ colorNegation := by
    funext c
    exact (boxRestriction_colorNegation n c).symm
  rw [hcomm, ← Measure.map_map (measurable_boxRestriction n) measurable_colorNegation,
    (measurePreserving_colorNegation_shiftedColoringLaw π hrev).map_eq]
  rfl

/-- The eastern endpoint of the unit edge in `BoxColoring 1`. -/
def boxEastOne : Rectangle (1 : ℤ) (1 : ℤ) :=
  ⟨(1, 0), by simp [Rectangle, Prod.le_def]⟩

/-- The ordered colours at the origin and its eastern neighbour in the unit box. -/
def eastColorPair (c : BoxColoring 1) : ZMod 3 × ZMod 3 :=
  (c.1 (boxOrigin 1), c.1 boxEastOne)

/-- The exact two-site cylinder law on the east edge of the unit box. -/
noncomputable def boxEastPairLaw (π : ProbabilityMeasure Environment) :
    ProbabilityMeasure (ZMod 3 × ZMod 3) :=
  marginal (boxLaw (shiftedColoringLaw π) 1) eastColorPair

/-- Simultaneous addition of one colour at both endpoints. -/
def pairAddEquiv (t : ZMod 3) : (ZMod 3 × ZMod 3) ≃ (ZMod 3 × ZMod 3) :=
  Equiv.prodCongr (colorAddEquiv t) (colorAddEquiv t)

/-- Simultaneous negation at both endpoints. -/
def pairNegEquiv : (ZMod 3 × ZMod 3) ≃ (ZMod 3 × ZMod 3) :=
  Equiv.prodCongr colorNegEquiv colorNegEquiv

/-- The raw east-edge cylinder is invariant under diagonal colour addition. -/
lemma boxEastPairLaw_map_add (π : ProbabilityMeasure Environment) (t : ZMod 3) :
    marginal (boxEastPairLaw π) (pairAddEquiv t) = boxEastPairLaw π := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (pairAddEquiv t)
    (Measure.map eastColorPair
      (boxLaw (shiftedColoringLaw π) 1 : Measure (BoxColoring 1))) = _
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hcomm : (pairAddEquiv t : ZMod 3 × ZMod 3 → ZMod 3 × ZMod 3) ∘ eastColorPair =
      eastColorPair ∘ boxColorTranslation 1 t := rfl
  rw [hcomm, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    map_boxColorTranslation]
  rfl

/-- Under native reversal invariance, the raw east-edge cylinder is also
invariant under diagonal colour negation. -/
lemma boxEastPairLaw_map_neg (π : ProbabilityMeasure Environment)
    (hrev : MeasurePreserving SquareIce.reverse (π : Measure Environment)
      (π : Measure Environment)) :
    marginal (boxEastPairLaw π) pairNegEquiv = boxEastPairLaw π := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map pairNegEquiv
    (Measure.map eastColorPair
      (boxLaw (shiftedColoringLaw π) 1 : Measure (BoxColoring 1))) = _
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hcomm : (pairNegEquiv : ZMod 3 × ZMod 3 → ZMod 3 × ZMod 3) ∘ eastColorPair =
      eastColorPair ∘ boxColorNegation 1 := rfl
  rw [hcomm, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    map_boxColorNegation π 1 hrev]
  rfl

/-- Atoms of a finite pushforward by an equivalence are atoms at its inverse. -/
lemma measureMass_marginal_equiv_atom {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (ν : ProbabilityMeasure α) (e : α ≃ β) (b : β) :
    measureMass (marginal ν e) b = measureMass ν (e.symm b) := by
  classical
  unfold measureMass marginal
  rw [ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton b)]
  congr 1
  ext a
  change e a = b ↔ a = e.symm b
  constructor
  · intro h
    rw [← h]
    exact (e.symm_apply_apply a).symm
  · intro h
    rw [h, e.apply_symm_apply]

/-- Properness makes every diagonal east-edge atom exactly zero. -/
theorem measureMass_boxEastPairLaw_diagonal (π : ProbabilityMeasure Environment)
    (a : ZMod 3) : measureMass (boxEastPairLaw π) (a, a) = 0 := by
  classical
  have hne (c : BoxColoring 1) : c.1 (boxOrigin 1) ≠ c.1 boxEastOne := by
    apply c.2
    exact Or.inl rfl
  unfold measureMass boxEastPairLaw marginal
  rw [ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton (a, a))]
  have hpre : eastColorPair ⁻¹' ({(a, a)} : Set (ZMod 3 × ZMod 3)) = ∅ := by
    ext c
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    exact hne c (hf.trans hs.symm)
  rw [hpre]
  simp

/-- A nonzero difference in `ZMod 3` is one of its two unit increments. -/
lemma sub_eq_one_or_neg_one {a b : ZMod 3} (hab : a ≠ b) :
    b - a = 1 ∨ b - a = -1 := by
  revert a b
  decide +kernel

/-- Signed colour translations determine the complete off-diagonal distribution:
when diagonal atoms vanish, each has mass `1 / 6`. -/
theorem measureMass_pair_eq_one_sixth_of_invariants
    (ν : ProbabilityMeasure (ZMod 3 × ZMod 3))
    (hadd : ∀ t : ZMod 3, marginal ν (pairAddEquiv t) = ν)
    (hneg : marginal ν pairNegEquiv = ν)
    (hdiag : ∀ a : ZMod 3, measureMass ν (a, a) = 0)
    {a b : ZMod 3} (hab : a ≠ b) : measureMass ν (a, b) = 1 / 6 := by
  classical
  have hadd' (x d : ZMod 3) :
      measureMass ν (x, x + d) = measureMass ν (0, d) := by
    have h := congrArg (fun τ : ProbabilityMeasure (ZMod 3 × ZMod 3) =>
      measureMass τ (x, x + d)) (hadd x)
    rw [measureMass_marginal_equiv_atom] at h
    simpa [pairAddEquiv, colorAddEquiv, sub_eq_add_neg, add_assoc, add_comm,
      add_left_comm] using h.symm
  have hneg' : measureMass ν (0, -1) = measureMass ν (0, 1) := by
    have h := congrArg (fun τ : ProbabilityMeasure (ZMod 3 × ZMod 3) =>
      measureMass τ (0, 1)) hneg
    rw [measureMass_marginal_equiv_atom] at h
    simpa [pairNegEquiv, colorNegEquiv] using h
  have hoff : ∀ p : ZMod 3 × ZMod 3, p.1 ≠ p.2 →
      measureMass ν p = measureMass ν (0, 1) := by
    rintro ⟨x, y⟩ hxy
    have hy : y = x + (y - x) := by abel
    rw [hy, hadd' x (y - x)]
    rcases sub_eq_one_or_neg_one hxy with hd | hd
    · rw [hd]
    · rw [hd, hneg']
  let off := Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ≠ p.2)
  let diagonal := Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => ¬ p.1 ≠ p.2)
  have hoffsum : (∑ p ∈ off, measureMass ν p) = 6 * measureMass ν (0, 1) := by
    calc
      (∑ p ∈ off, measureMass ν p) = ∑ _p ∈ off, measureMass ν (0, 1) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact hoff p (Finset.mem_filter.mp hp).2
      _ = 6 * measureMass ν (0, 1) := by
        have hcard : off.card = 6 := by
          unfold off
          decide +kernel
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        norm_num
  have hdiagsum : (∑ p ∈ diagonal, measureMass ν p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have heq : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
    rcases p with ⟨x, y⟩
    simp only at heq
    subst y
    exact hdiag x
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : ZMod 3 × ZMod 3 => p.1 ≠ p.2) (measureMass ν)
  change (∑ p ∈ off, measureMass ν p) + (∑ p ∈ diagonal, measureMass ν p) =
    ∑ p ∈ Finset.univ, measureMass ν p at hsplit
  have hsix : 6 * measureMass ν (0, 1) = 1 := by
    calc
      6 * measureMass ν (0, 1) = ∑ p ∈ off, measureMass ν p := hoffsum.symm
      _ = (∑ p ∈ off, measureMass ν p) + ∑ p ∈ diagonal, measureMass ν p := by
        rw [hdiagsum, add_zero]
      _ = ∑ p ∈ Finset.univ, measureMass ν p := hsplit
      _ = 1 := sum_measureMass ν
  have hbase : measureMass ν (0, 1) = 1 / 6 := by
    norm_num at hsix ⊢
    linarith
  exact (hoff (a, b) hab).trans hbase

/-- Every finite unrestricted positive-even square law is arrow-reversal
invariant, with no limiting or sector hypothesis. -/
theorem measurePreserving_reverse_evenTorusProbability (k : ℕ) :
    MeasurePreserving SquareIce.reverse (evenTorusProbability k : Measure Environment)
      (evenTorusProbability k : Measure Environment) := by
  rw [evenTorusProbability_eq_torusProbability]
  exact ⟨InfiniteVolume.measurable_reverse, finiteVolumeMeasure_reverse _⟩

/-- Exact off-diagonal east-edge masses under native reversal invariance. -/
theorem measureMass_boxEastPairLaw_of_ne (π : ProbabilityMeasure Environment)
    (hrev : MeasurePreserving SquareIce.reverse (π : Measure Environment)
      (π : Measure Environment)) {a b : ZMod 3} (hab : a ≠ b) :
    measureMass (boxEastPairLaw π) (a, b) = 1 / 6 := by
  apply measureMass_pair_eq_one_sixth_of_invariants
    (boxEastPairLaw π) (boxEastPairLaw_map_add π)
    (boxEastPairLaw_map_neg π hrev) (measureMass_boxEastPairLaw_diagonal π) hab

/-- The actual unrestricted even-square east-edge cylinder has mass `1 / 6`
at each of its six ordered proper colour pairs, at every finite stage. -/
theorem measureMass_boxEastPairLaw_evenTorus (k : ℕ) {a b : ZMod 3} (hab : a ≠ b) :
    measureMass (boxEastPairLaw (evenTorusProbability k)) (a, b) = 1 / 6 :=
  measureMass_boxEastPairLaw_of_ne (evenTorusProbability k)
    (measurePreserving_reverse_evenTorusProbability k) hab

/-- Every weak cluster of the unrestricted even-square family has exactly the
same six off-diagonal east-edge masses. -/
theorem measureMass_boxEastPairLaw_evenTorus_cluster
    {ρ : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hρ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ))
    {a b : ZMod 3} (hab : a ≠ b) :
    measureMass (boxEastPairLaw ρ) (a, b) = 1 / 6 := by
  apply measureMass_boxEastPairLaw_of_ne ρ _ hab
  apply measurePreserving_reverse_of_torus_cluster (φ := fun i => 2 * φ i + 1)
  simpa only [Function.comp_def, ← evenTorusProbability_eq_torusProbability] using hρ

end

end SquareIce.TorusLimit.CommonLimit.RawConvergence.EdgeColoring
