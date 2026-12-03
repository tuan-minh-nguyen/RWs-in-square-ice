/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaSecondLargeDomainResampling

/-!
# Measure and raw-padding clients of the second large-domain resample

The finite PMF construction is converted to actual `ProbabilityMeasure`s.
Independence is proved on the finite sample space, preserved under padding of
the whole second configuration, and then pushed forward to raw full fields.
The final clients expose exactly the two marginal equations, retained-exterior
independence, and one uniform real-measure failure bound consumed by
`WholeInteriorLimit.nonempty_properInteriorExteriorCoupling`.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.SecondLargeDomain.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinka.SecondLargeDomain
open SquareIce.RaySpinka.WholeInteriorLimit

noncomputable section
set_option warningAsError true

/-- A finite PMF as a genuine `ProbabilityMeasure`, with no new assumptions. -/
def pmfProbabilityMeasure {X : Type*} [MeasurableSpace X] (p : PMF X) :
    ProbabilityMeasure X :=
  ⟨p.toMeasure, inferInstance⟩

@[simp] lemma coe_pmfProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (p : PMF X) : (pmfProbabilityMeasure p : Measure X) = p.toMeasure := rfl

/-- PMF pushforward and `ProbabilityMeasure.map` agree exactly. -/
lemma pmfProbabilityMeasure_map {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (p : PMF X) (u : X → Y) (hu : Measurable u) :
    pmfProbabilityMeasure (p.map u) = (pmfProbabilityMeasure p).map hu.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  exact (PMF.toMeasure_map u p hu).symm

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Nonempty X]
variable [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace E]

/-- Integral form of the resampled factorization gives genuine `IndepFun`, not
merely a named covariance premise or an independent-product replacement. -/
lemma indepFun_secondResampling_of_exteriorFactorization
    (p : PMF (X × Y)) (e : X → E) (hfactor : ExteriorFactorization p e) :
    IndepFun (fun xz : X × X => e xz.1) Prod.snd (secondResampling p).toMeasure := by
  apply (indepFun_iff_integral_comp_mul
    (μ := (secondResampling p).toMeasure)
    (hfm := measurable_of_finite _) (hgm := measurable_of_finite _)).2
  intro φ ψ _hφ _hψ _hφint _hψint
  simp only [Function.comp_def]
  calc
    (∫ xz, φ (e xz.1) * ψ xz.2 ∂(secondResampling p).toMeasure) =
      Coupling.expect (secondResampling p) (fun xz => φ (e xz.1) * ψ xz.2) :=
      (expect_eq_integral (secondResampling p)
        (fun xz => φ (e xz.1) * ψ xz.2)).symm
    _ = Coupling.expect (secondResampling p) (fun xz => φ (e xz.1)) *
        Coupling.expect (secondResampling p) (fun xz => ψ xz.2) :=
      secondResampling_expect_exterior_mul_output p e hfactor φ ψ
    _ = (∫ xz, φ (e xz.1) ∂(secondResampling p).toMeasure) *
        (∫ xz, ψ xz.2 ∂(secondResampling p).toMeasure) := by
      rw [expect_eq_integral, expect_eq_integral]

omit [Fintype X] [Nonempty X] [MeasurableSingletonClass X] in
/-- Independence transfers through a joint measurable pushforward.  The two
random variables may use different codomains, but must commute with the joint
padding map as stated. -/
lemma indepFun_map_prodMap {R U : Type*} [MeasurableSpace R] [MeasurableSpace U]
    (q : PMF (X × X)) {f : X × X → E} {g : X × X → U}
    (hindep : IndepFun f g q.toMeasure) (pad : X → R) (hpad : Measurable pad)
    (F : R × R → E) (G : R × R → U) (hF : Measurable F) (hG : Measurable G)
    (hf : ∀ x z, F (pad x, pad z) = f (x, z))
    (hg : ∀ x z, G (pad x, pad z) = g (x, z)) :
    IndepFun F G (Measure.map (Prod.map pad pad) q.toMeasure) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hpair : Measurable (Prod.map pad pad) := hpad.prodMap hpad
  rw [Measure.map_apply hpair ((hF hs).inter (hG ht)),
    Measure.map_apply hpair (hF hs), Measure.map_apply hpair (hG ht)]
  have hinter : (Prod.map pad pad) ⁻¹' (F ⁻¹' s ∩ G ⁻¹' t) =
      f ⁻¹' s ∩ g ⁻¹' t := by
    ext ⟨x, z⟩
    simp [hf, hg]
  have hleft : (Prod.map pad pad) ⁻¹' (F ⁻¹' s) = f ⁻¹' s := by
    ext ⟨x, z⟩
    simp [hf]
  have hright : (Prod.map pad pad) ⁻¹' (G ⁻¹' t) = g ⁻¹' t := by
    ext ⟨x, z⟩
    simp [hg]
  rw [hinter, hleft, hright]
  exact hindep.measure_inter_preimage_eq_mul s t hs ht

variable {R : Type*} [MeasurableSpace R]

/-- The visible resampled pair, padded to arbitrary raw configurations. -/
noncomputable def rawSecondResampling (p : PMF (X × Y)) (pad : X → R)
    (hpad : Measurable pad) : ProbabilityMeasure (R × R) :=
  (pmfProbabilityMeasure (secondResampling p)).map (hpad.prodMap hpad).aemeasurable

omit [Fintype Y] [MeasurableSingletonClass X] in
@[simp] lemma coe_rawSecondResampling (p : PMF (X × Y)) (pad : X → R)
    (hpad : Measurable pad) :
    (rawSecondResampling p pad hpad : Measure (R × R)) =
      Measure.map (Prod.map pad pad) (secondResampling p).toMeasure := rfl

omit [Fintype Y] [MeasurableSingletonClass X] in
/-- Both raw padded marginals are the original larger-domain law. -/
@[simp] lemma rawSecondResampling_map_fst (p : PMF (X × Y)) (pad : X → R)
    (hpad : Measurable pad) :
    (rawSecondResampling p pad hpad).map measurable_fst.aemeasurable =
      (pmfProbabilityMeasure (p.map Prod.fst)).map hpad.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map Prod.fst (Measure.map (Prod.map pad pad)
    (secondResampling p).toMeasure) = Measure.map pad (p.map Prod.fst).toMeasure
  rw [Measure.map_map measurable_fst (hpad.prodMap hpad)]
  change Measure.map (pad ∘ Prod.fst) (secondResampling p).toMeasure = _
  rw [← Measure.map_map hpad measurable_fst,
    PMF.toMeasure_map Prod.fst (secondResampling p) measurable_fst,
    secondResampling_map_fst]

omit [MeasurableSingletonClass X] in
/-- The resampled second raw marginal is likewise the larger-domain law. -/
@[simp] lemma rawSecondResampling_map_snd (p : PMF (X × Y)) (pad : X → R)
    (hpad : Measurable pad) :
    (rawSecondResampling p pad hpad).map measurable_snd.aemeasurable =
      (pmfProbabilityMeasure (p.map Prod.fst)).map hpad.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map Prod.snd (Measure.map (Prod.map pad pad)
    (secondResampling p).toMeasure) = Measure.map pad (p.map Prod.fst).toMeasure
  rw [Measure.map_map measurable_snd (hpad.prodMap hpad)]
  change Measure.map (pad ∘ Prod.snd) (secondResampling p).toMeasure = _
  rw [← Measure.map_map hpad measurable_snd,
    PMF.toMeasure_map Prod.snd (secondResampling p) measurable_snd,
    secondResampling_map_snd]

/-- Generic raw independence after conditional resampling.  The original
factorization is for `e` on the finite larger-domain configurations. -/
lemma rawSecondResampling_indepFun
    (p : PMF (X × Y)) (e : X → E) (hfactor : ExteriorFactorization p e)
    (pad : X → R) (hpad : Measurable pad)
    (F : R × R → E) (G : R × R → R) (hF : Measurable F) (hG : Measurable G)
    (hf : ∀ x z, F (pad x, pad z) = e x)
    (hg : ∀ x z, G (pad x, pad z) = pad z) :
    IndepFun F G (rawSecondResampling p pad hpad : Measure (R × R)) := by
  have hbase := indepFun_secondResampling_of_exteriorFactorization p e hfactor
  have hcomp := hbase.comp measurable_id hpad
  change IndepFun F G (Measure.map (Prod.map pad pad) (secondResampling p).toMeasure)
  apply indepFun_map_prodMap (secondResampling p) hcomp pad hpad F G hF hG
  · intro x z
    simpa only [Function.comp_def, id_eq] using hf x z
  · intro x z
    simpa only [Function.comp_def] using hg x z

omit [Fintype Y] in
/-- Real probability of a raw event after padding equals finite PMF probability
of its exact pullback. -/
lemma rawSecondResampling_real_event (p : PMF (X × Y)) (pad : X → R)
    (hpad : Measurable pad) (T : Set (R × R)) (hT : MeasurableSet T) :
    (rawSecondResampling p pad hpad : Measure (R × R)).real T =
      Coupling.probability (secondResampling p) ((Prod.map pad pad) ⁻¹' T) := by
  change (Measure.map (Prod.map pad pad) (secondResampling p).toMeasure).real T = _
  rw [Measure.real, Measure.map_apply (hpad.prodMap hpad) hT,
    probability_eq_toMeasure_real (secondResampling p) ((hpad.prodMap hpad) hT),
    Measure.real]

/-- The actual raw whole-interior event has failure at most `2ε`.  The input is
one failure estimate on the preceding pair, after its explicit comparison into
the larger-domain type. -/
lemma rawSecondResampling_real_interiorDisagreement_le
    (p : PMF (X × Y)) (pad : X → SquareIce.InfiniteVolume.Lattice → ZMod 3)
    (hpad : Measurable pad) (cmp : Y → X) (I : Finset SquareIce.InfiniteVolume.Lattice)
    {ε : ℝ}
    (hfailure : Coupling.probability (p.map fun xy => (xy.1, cmp xy.2))
      ((Prod.map pad pad) ⁻¹' interiorDisagreement I) ≤ ε) :
    (rawSecondResampling p pad hpad : Measure
      ((SquareIce.InfiniteVolume.Lattice → ZMod 3) ×
        (SquareIce.InfiniteVolume.Lattice → ZMod 3))).real
      (interiorDisagreement I) ≤ 2 * ε := by
  rw [rawSecondResampling_real_event p pad hpad _
    (isClopen_interiorDisagreement I).1.measurableSet]
  apply secondResampling_probability_le_two_mul p cmp _ hfailure
  intro x z y h
  change (pad x, pad z) ∈ interiorDisagreement I at h
  change (pad x, pad (cmp y)) ∈ interiorDisagreement I ∨
    (pad z, pad (cmp y)) ∈ interiorDisagreement I
  obtain ⟨v, hv, hne⟩ := mem_interiorDisagreement_iff.mp h
  by_cases hxy : pad x v = pad (cmp y) v
  · apply Or.inr
    apply mem_interiorDisagreement_iff.mpr
    refine ⟨v, hv, ?_⟩
    intro hzy
    exact hne (hxy.trans hzy.symm)
  · apply Or.inl
    exact mem_interiorDisagreement_iff.mpr ⟨v, hv, hxy⟩

section LimitClient

/-- **Literal downstream whole-interior client.**  The preceding finite pairs
are inputs with their actual first/second joint laws, retained-exterior
factorization and one whole-interior failure bound.  No covariance template,
`celcoupl`, `celmix`, weak-compactness fact, or protected power is added here.
The only convergence premise is the already required convergence of the raw
padded larger-domain law. -/
theorem nonempty_properInteriorExteriorCoupling_of_secondResampling
    {X Y : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)]
    (p : ∀ n, PMF (X n × Y n))
    (pad : ∀ n, X n → (SquareIce.InfiniteVolume.Lattice → ZMod 3))
    (hpad : ∀ n, Measurable (pad n)) (cmp : ∀ n, Y n → X n)
    (μ : ProbabilityMeasure SquareIce.TorusLimit.M7.ProperColoring)
    (D : ℕ → Set SquareIce.InfiniteVolume.Lattice)
    (C : Set SquareIce.InfiniteVolume.Lattice)
    (I : Finset SquareIce.InfiniteVolume.Lattice) (ε : ℝ)
    (hμ : Tendsto (fun n =>
        (pmfProbabilityMeasure ((p n).map Prod.fst)).map (hpad n).aemeasurable)
      atTop (𝓝 (μ.map measurable_subtype_coe.aemeasurable)))
    (hD : ∀ s : SquareIce.InfiniteVolume.Lattice, ∀ᶠ n in atTop, s ∈ D n)
    (hfactor : ∀ n, ExteriorFactorization (p n)
      (fun x (s : ↥(D n \ C)) => pad n x s.1))
    (hfailure : ∀ᶠ n in atTop,
      Coupling.probability ((p n).map fun xy => (xy.1, cmp n xy.2))
        ((Prod.map (pad n) (pad n)) ⁻¹' interiorDisagreement I) ≤ ε) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I (2 * ε)) := by
  let Q : ℕ → ProbabilityMeasure
      ((SquareIce.InfiniteVolume.Lattice → ZMod 3) ×
        (SquareIce.InfiniteVolume.Lattice → ZMod 3)) := fun n =>
    rawSecondResampling (p n) (pad n) (hpad n)
  apply nonempty_properInteriorExteriorCoupling Q μ D C I (2 * ε)
  · simpa only [Q, rawSecondResampling_map_fst] using hμ
  · simpa only [Q, rawSecondResampling_map_snd] using hμ
  · exact hD
  · intro n
    have hmeas : Measurable
        (fun (ω : (SquareIce.InfiniteVolume.Lattice → ZMod 3) ×
          (SquareIce.InfiniteVolume.Lattice → ZMod 3))
          (s : ↥(D n \ C)) => ω.1 s.1) :=
      measurable_pi_lambda _ fun s => (measurable_pi_apply s.1).comp measurable_fst
    dsimp only [Q]
    exact rawSecondResampling_indepFun (p n)
      (fun x (s : ↥(D n \ C)) => pad n x s.1) (hfactor n) (pad n) (hpad n)
      _ Prod.snd hmeas measurable_snd (fun _ _ => rfl) (fun _ _ => rfl)
  · filter_upwards [hfailure] with n hn
    exact rawSecondResampling_real_interiorDisagreement_le
      (p n) (pad n) (hpad n) (cmp n) I hn

end LimitClient

end

end SquareIce.RaySpinka.SecondLargeDomain.Client
