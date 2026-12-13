import SquareIce.DKKLM.Spin.AuxiliaryLaw
import SquareIce.TorusLimit.CommonLimitConstruction
import SquareIce.TorusLimit.Bridge.CommonLimitBridge

set_option autoImplicit false

/-!
# The square-ice arrow limit of the original E8 ensemble

At weight one the arrow marginal of the E8 auxiliary law is uniform on
the E8 sector. The sector contains every both-zero-winding configuration.
Using the finite-box fibre bound and the zero-winding entropy density, we
identify its arrow limit with the unrestricted square-ice arrow limit
under maximal-colouring entropy uniqueness.
-/

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume EnvironmentCompact Entropy FiniteEntropy M7
open CommonLimit.Bridge CommonLimitConstruction ConditionalFiber

noncomputable section

attribute [local instance 10000]
  e8EnvironmentFintype zeroWindingFintype zeroWindingPositiveEvenNonempty

private instance e8Nonempty (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)] :
    Nonempty (E8Environment L) :=
  Nonempty.map ofZeroWinding inferInstance

private lemma e8PMF_one_apply (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (a : State L) :
    e8PMF L 1 le_rfl a =
      if a.2 = evenAgreements a.1.1.1
      then (2 * (Fintype.card (E8Environment L) : ℝ≥0∞))⁻¹ else 0 := by
  classical
  rw [e8PMF_apply, normalizer_eq L 1 le_rfl]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_one,
    ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast, stateWeight,
    auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _]
  split <;> simp

/-- At square ice every agreeing even diagonal is open on the E8 support. -/
theorem e8PMF_one_edges_of_mem_support {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    {a : State L} (ha : a ∈ (e8PMF L 1 le_rfl).support) :
    a.2 = evenAgreements a.1.1.1 := by
  by_contra h
  exact ((PMF.mem_support_iff _ _).mp ha) (by simp [e8PMF_one_apply, h])

/-- Forgetting the auxiliary edges at square ice gives the uniform law on
the full E8 sector with its Boolean gauge. -/
theorem e8PMF_one_map_fst (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)] :
    (e8PMF L 1 le_rfl).map Prod.fst =
      PMF.uniformOfFintype (E8Environment L × Bool) := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, PMF.uniformOfFintype_apply]
  simp only [e8PMF_one_apply, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.card_prod,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, mul_comm]

/-- At square ice, projecting the auxiliary law to arrows gives the uniform
law on the full E8 sector, including nonzero period gains. -/
theorem e8PMF_one_map_arrows (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)] :
    (e8PMF L 1 le_rfl).map (fun a => a.1.1) =
      PMF.uniformOfFintype (E8Environment L) := by
  classical
  rw [show (fun a : State L => a.1.1) = Prod.fst ∘ Prod.fst from rfl, ← PMF.map_comp,
    e8PMF_one_map_fst]
  ext ω
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, Fintype.sum_bool, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← two_mul, ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top)
    (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_left_comm, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top, mul_one]

/-- The uniform arrow law on the E8 sector lifted to the plane. -/
def e8ArrowProbability (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)] :
    ProbabilityMeasure Environment :=
  ⟨Measure.map (fun a : E8Environment L => periodicLift a.1)
    (PMF.uniformOfFintype (E8Environment L)).toMeasure,
    Measure.isProbabilityMeasure_map
      ((measurable_periodicLift L).comp Measurable.of_discrete).aemeasurable⟩

private lemma e8_translate {L : ℕ} [NeZero L] (z : Vertex L) (ω : E8Environment L) :
    HasEightPeriodGains L (normalizedHeight (periodicLift (z +ᵥ ω.1))) := by
  apply (hasEightPeriodGains_iff_same_residue _).2
  intro x y hxy
  let w := vertexRep L z
  have hw : vertexMod L w = z := vertexMod_vertexRep L z
  have hres : vertexMod L (x + w) = vertexMod L (y + w) := by
    rw [vertexMod_add, vertexMod_add, hxy]
  have h := (hasEightPeriodGains_iff_same_residue ω.1).1 ω.2 (x + w) (y + w) hres
  rw [← hw, periodicLift_translate, normalizedHeight_translate]
  dsimp only
  rwa [sub_sub_sub_cancel_right]

private def e8TranslateEquiv (L : ℕ) [NeZero L] (z : Vertex L) :
    E8Environment L ≃ E8Environment L :=
  (SquareIce.TorusLimit.translateEquiv L z).subtypeEquiv (fun ω => by
    constructor
    · exact fun h => e8_translate z ⟨ω, h⟩
    · intro h
      have h' := e8_translate (-z) ⟨(SquareIce.TorusLimit.translateEquiv L z) ω, h⟩
      simpa only [SquareIce.TorusLimit.translateEquiv, AddAction.toPerm_apply, neg_vadd_vadd]
        using h')

/-- Lifting the uniform E8 arrow law preserves lattice stationarity. -/
theorem measurePreserving_translate_e8ArrowProbability (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (z : Lattice) :
    MeasurePreserving (translate z) (e8ArrowProbability L : Measure Environment)
      (e8ArrowProbability L : Measure Environment) := by
  refine ⟨InfiniteVolume.measurable_translate z, ?_⟩
  let f : E8Environment L → Environment := fun ω => periodicLift ω.1
  have hf : Measurable f := (measurable_periodicLift L).comp Measurable.of_discrete
  let e := e8TranslateEquiv L (vertexMod L z)
  change Measure.map (translate z) (Measure.map f (PMF.uniformOfFintype _).toMeasure) = _
  rw [Measure.map_map (InfiniteVolume.measurable_translate z) hf]
  have hcomp : translate z ∘ f = f ∘ e := by
    funext ω
    exact (periodicLift_translate L ω.1 z).symm
  rw [hcomp, ← Measure.map_map hf (Measurable.of_discrete : Measurable e),
    uniformPmfMeasure_map_equiv e]
  rfl

/-- E8 arrow marginals on the increasing positive even square tori. -/
def e8ArrowSequence (k : ℕ) : ProbabilityMeasure Environment :=
  e8ArrowProbability (2 * (k + 1))

private lemma zeroWindingEntropyLower_le_e8BoxEntropy (k : ℕ) :
    zeroWindingEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (e8ArrowSequence k)) (2 * k + 1)) := by
  classical
  let L := 2 * (k + 1)
  let p : IceEnvironment L → Prop :=
    fun ω => HasEightPeriodGains L (normalizedHeight (periodicLift ω))
  let f : E8Environment L → Environment := fun ω => periodicLift ω.1
  have hf : Measurable f := (measurable_periodicLift L).comp Measurable.of_discrete
  have hbox := boxLaw_shifted_eq_map_uniform_of_source
    (e8ArrowSequence k) f hf rfl (2 * k + 1)
  have hcard : Fintype.card (ZeroWindingEnvironment L) ≤ Fintype.card (E8Environment L) :=
    Fintype.card_le_of_injective ofZeroWinding (fun _ _ h =>
      Subtype.ext (congrArg (fun a : E8Environment L => a.1) h))
  have hpos : (0 : ℝ) < Fintype.card (ZeroWindingEnvironment L) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hlog := Real.log_le_log hpos (by exact_mod_cast hcard :
    (Fintype.card (ZeroWindingEnvironment L) : ℝ) ≤ Fintype.card (E8Environment L))
  have hbound := log_card_sub_two_mul_log_two_le_probabilityEntropy_of_uniform_prod_map
    (α := E8Environment L) _ (sectorShiftedBoxMap L (2 * k + 1) p) Measurable.of_discrete
    hbox (2 * k + 1 + 1) (fun b t => card_sectorShiftedBoxMap_fiber_le L (2 * k + 1) (by dsimp [L]; omega) p b t)
  rw [evenBoxIndex_add_one] at hbound
  exact (sub_le_sub_right hlog _).trans hbound

/-- The genuine E8 arrow sequence has the same limit as the unrestricted
rectangular sequence at square ice. The uniqueness hypothesis is the same
one used for the unrestricted and zero-winding limit identification. -/
theorem tendsto_e8ArrowSequence (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    Tendsto e8ArrowSequence atTop (𝓝 H.law) :=
  native_tendsto_of_entropy H U
    (fun k => measurePreserving_translate_e8ArrowProbability (2 * (k + 1)))
    zeroWindingEntropyLower_le_e8BoxEntropy tendsto_zeroWindingEntropyLower_div

end

end SquareIce.TorusLimit.DKKLMAuxiliary
