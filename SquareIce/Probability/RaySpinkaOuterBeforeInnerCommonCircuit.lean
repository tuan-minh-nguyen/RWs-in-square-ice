import SquareIce.Probability.RaySpinkaAdaptiveExteriorIndependence

/-!
# One finite outer-before-inner common-circuit coupling

On a common enclosed region, equality on its separating circuit permits the
interiors of two proper colourings to be exchanged. The exchange is an
involution of the product configuration space. Consequently it preserves the
independent uniform product exactly. The returned pair keeps the original
second colouring and replaces only the first one, so the two outputs agree on
the whole common region exactly on the successful-circuit event. Values of
the first output outside that region are unchanged.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka
open FiniteColoringModel
noncomputable section
local instance outerBeforeInnerPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
variable {V W K : Type*} [Fintype V] [Fintype W] [Fintype K]

/-- A common labelled interior and circuit on which two finite colouring
models have the same local proper-colouring constraints. Every edge leaving
the common interior has its interior endpoint on the circuit. Frozen interior
vertices are also on the circuit. -/
structure CommonCircuitSpliceSpec (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (ι : K → V) (κ : K → W)
    (C : Finset K) : Prop where
  injective_left : Function.Injective ι
  injective_right : Function.Injective κ
  adj_iff : ∀ k l, M.Adj (ι k) (ι l) ↔ N.Adj (κ k) (κ l)
  mem_circuit_of_left_adj_inside_outside : ∀ k z,
    M.Adj (ι k) z → z ∉ Set.range ι → k ∈ C
  mem_circuit_of_left_adj_outside_inside : ∀ k z,
    M.Adj z (ι k) → z ∉ Set.range ι → k ∈ C
  mem_circuit_of_right_adj_inside_outside : ∀ k z,
    N.Adj (κ k) z → z ∉ Set.range κ → k ∈ C
  mem_circuit_of_right_adj_outside_inside : ∀ k z,
    N.Adj z (κ k) → z ∉ Set.range κ → k ∈ C
  mem_circuit_of_frozen_left : ∀ k, ι k ∈ M.frozen → k ∈ C
  mem_circuit_of_frozen_right : ∀ k, κ k ∈ N.frozen → k ∈ C

omit [Fintype V] [Fintype W] [Fintype K] in
/-- Exchange the two sides of a common-circuit specification. -/
theorem CommonCircuitSpliceSpec.symm {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) :
    CommonCircuitSpliceSpec N M κ ι C where
  injective_left := s.injective_right
  injective_right := s.injective_left
  adj_iff k l := (s.adj_iff k l).symm
  mem_circuit_of_left_adj_inside_outside := s.mem_circuit_of_right_adj_inside_outside
  mem_circuit_of_left_adj_outside_inside := s.mem_circuit_of_right_adj_outside_inside
  mem_circuit_of_right_adj_inside_outside := s.mem_circuit_of_left_adj_inside_outside
  mem_circuit_of_right_adj_outside_inside := s.mem_circuit_of_left_adj_outside_inside
  mem_circuit_of_frozen_left := s.mem_circuit_of_frozen_right
  mem_circuit_of_frozen_right := s.mem_circuit_of_frozen_left

/-- Equality of two colourings on the selected common circuit. -/
def CommonCircuit {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (ι : K → V) (κ : K → W) (C : Finset K)
    (a : Coloring M) (b : Coloring N) : Prop :=
  ∀ k ∈ C, a.1 (ι k) = b.1 (κ k)

/-- Equality on the whole selected common interior. -/
def CommonInteriorAgreement {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} (ι : K → V) (κ : K → W)
    (a : Coloring M) (b : Coloring N) : Prop :=
  ∀ k, a.1 (ι k) = b.1 (κ k)

omit [Fintype K] in
lemma CommonCircuit.symm {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} {ι : K → V} {κ : K → W} {C : Finset K}
    {a : Coloring M} {b : Coloring N}
    (h : CommonCircuit ι κ C a b) : CommonCircuit κ ι C b a :=
  fun k hk => (h k hk).symm

/-- Insert donor values at the labelled common interior. -/
def spliceColorWithin [Nonempty K] (ι : K → V) (κ : K → W)
    (donor : W → ZMod 3) (outer : V → ZMod 3) (z : V) : ZMod 3 :=
  if z ∈ Set.range ι then donor (κ (Function.invFun ι z)) else outer z

omit [Fintype V] [Fintype W] in
lemma spliceColorWithin_of_mem [Nonempty K] {ι : K → V} {κ : K → W}
    (hι : Function.Injective ι) (donor : W → ZMod 3) (outer : V → ZMod 3)
    (k : K) : spliceColorWithin ι κ donor outer (ι k) = donor (κ k) := by
  classical
  rw [spliceColorWithin, if_pos ⟨k, rfl⟩]
  congr 2
  exact Function.leftInverse_invFun hι k

omit [Fintype V] [Fintype W] in
lemma spliceColorWithin_of_not_mem [Nonempty K] {ι : K → V} {κ : K → W}
    {donor : W → ZMod 3} {outer : V → ZMod 3} {z : V}
    (hz : z ∉ Set.range ι) :
    spliceColorWithin ι κ donor outer z = outer z := by
  simp [spliceColorWithin, hz]

private lemma proper_spliceColorWithin [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C)
    {a : Coloring M} {b : Coloring N} (hs : CommonCircuit ι κ C a b) :
    ∀ z w, M.Adj z w →
      spliceColorWithin ι κ b.1 a.1 z ≠ spliceColorWithin ι κ b.1 a.1 w := by
  intro z w hzw
  by_cases hz : z ∈ Set.range ι <;> by_cases hw : w ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hz
    obtain ⟨l, rfl⟩ := hw
    rw [spliceColorWithin_of_mem s.injective_left,
      spliceColorWithin_of_mem s.injective_left]
    exact b.2.1 (κ k) (κ l) ((s.adj_iff k l).mp hzw)
  · obtain ⟨k, rfl⟩ := hz
    have hk := s.mem_circuit_of_left_adj_inside_outside k w hzw hw
    rw [spliceColorWithin_of_mem s.injective_left,
      spliceColorWithin_of_not_mem hw, ← hs k hk]
    exact a.2.1 (ι k) w hzw
  · obtain ⟨l, rfl⟩ := hw
    have hl := s.mem_circuit_of_left_adj_outside_inside l z hzw hz
    rw [spliceColorWithin_of_not_mem hz,
      spliceColorWithin_of_mem s.injective_left, ← hs l hl]
    exact a.2.1 z (ι l) hzw
  · rw [spliceColorWithin_of_not_mem hz, spliceColorWithin_of_not_mem hw]
    exact a.2.1 z w hzw

private lemma frozen_spliceColorWithin [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C)
    {a : Coloring M} {b : Coloring N} (hs : CommonCircuit ι κ C a b) :
    ∀ z ∈ M.frozen, spliceColorWithin ι κ b.1 a.1 z = M.boundary z := by
  intro z hz
  by_cases hzrange : z ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hzrange
    rw [spliceColorWithin_of_mem s.injective_left,
      ← hs k (s.mem_circuit_of_frozen_left k hz)]
    exact a.2.2 (ι k) hz
  · rw [spliceColorWithin_of_not_mem hzrange]
    exact a.2.2 z hz

/-- The successful common-circuit splice as an actual proper colouring. -/
def commonCircuitSplice [Nonempty K] {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C)
    (a : Coloring M) (b : Coloring N) (hs : CommonCircuit ι κ C a b) : Coloring M :=
  ⟨spliceColorWithin ι κ b.1 a.1,
    proper_spliceColorWithin s hs, frozen_spliceColorWithin s hs⟩

@[simp] lemma commonCircuitSplice_apply_of_mem [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C)
    {a : Coloring M} {b : Coloring N} (hs : CommonCircuit ι κ C a b)
    (k : K) : (commonCircuitSplice s a b hs).1 (ι k) = b.1 (κ k) :=
  spliceColorWithin_of_mem s.injective_left _ _ k

@[simp] lemma commonCircuitSplice_apply_of_not_mem [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C)
    {a : Coloring M} {b : Coloring N} (hs : CommonCircuit ι κ C a b)
    {z : V} (hz : z ∉ Set.range ι) :
    (commonCircuitSplice s a b hs).1 z = a.1 z :=
  spliceColorWithin_of_not_mem hz

/-- Exchange the two interiors on success and do nothing on failure. -/
def commonCircuitSwap [Nonempty K] {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) :
    Coloring M × Coloring N → Coloring M × Coloring N :=
  fun p => if hs : CommonCircuit ι κ C p.1 p.2 then
    (commonCircuitSplice s p.1 p.2 hs,
      commonCircuitSplice s.symm p.2 p.1 hs.symm) else p

lemma commonCircuitSwap_commonCircuit [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) (p : Coloring M × Coloring N)
    (hs : CommonCircuit ι κ C p.1 p.2) :
    CommonCircuit ι κ C (commonCircuitSwap s p).1 (commonCircuitSwap s p).2 := by
  intro k hk
  simp only [commonCircuitSwap, dif_pos hs, commonCircuitSplice_apply_of_mem]
  exact (hs k hk).symm

/-- Exchanging interiors twice restores both original colourings. -/
theorem commonCircuitSwap_involutive [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) (p : Coloring M × Coloring N) :
    commonCircuitSwap s (commonCircuitSwap s p) = p := by
  classical
  by_cases hs : CommonCircuit ι κ C p.1 p.2
  · let q := commonCircuitSwap s p
    have hq : CommonCircuit ι κ C q.1 q.2 := commonCircuitSwap_commonCircuit s p hs
    have hswap : commonCircuitSwap s q =
        (commonCircuitSplice s q.1 q.2 hq,
          commonCircuitSplice s.symm q.2 q.1 hq.symm) := by
      simp only [commonCircuitSwap, dif_pos hq]
    change commonCircuitSwap s q = p
    rw [hswap]
    apply Prod.ext
    · apply Subtype.ext
      funext z
      by_cases hz : z ∈ Set.range ι
      · obtain ⟨k, rfl⟩ := hz
        rw [commonCircuitSplice_apply_of_mem]
        simpa only [q, commonCircuitSwap, dif_pos hs] using
          commonCircuitSplice_apply_of_mem s.symm hs.symm k
      · rw [commonCircuitSplice_apply_of_not_mem s hq hz]
        simpa only [q, commonCircuitSwap, dif_pos hs] using
          commonCircuitSplice_apply_of_not_mem s hs hz
    · apply Subtype.ext
      funext z
      by_cases hz : z ∈ Set.range κ
      · obtain ⟨k, rfl⟩ := hz
        rw [commonCircuitSplice_apply_of_mem]
        simpa only [q, commonCircuitSwap, dif_pos hs] using
          commonCircuitSplice_apply_of_mem s hs k
      · rw [commonCircuitSplice_apply_of_not_mem s.symm hq.symm hz]
        simpa only [q, commonCircuitSwap, dif_pos hs] using
          commonCircuitSplice_apply_of_not_mem s.symm hs.symm hz
  · simp [commonCircuitSwap, hs]

/-- The involutive exchange as a self-equivalence. -/
def commonCircuitSwapEquiv [Nonempty K] {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) :
    Coloring M × Coloring N ≃ Coloring M × Coloring N where
  toFun := commonCircuitSwap s
  invFun := commonCircuitSwap s
  left_inv := commonCircuitSwap_involutive s
  right_inv := commonCircuitSwap_involutive s

private lemma uniform_map_commonCircuitSwapEquiv [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (PMF.uniformOfFintype (Coloring M × Coloring N)).map
      (commonCircuitSwapEquiv s) = PMF.uniformOfFintype (Coloring M × Coloring N) := by
  classical
  apply PMF.ext
  intro p
  rw [PMF.map_apply, tsum_eq_single ((commonCircuitSwapEquiv s).symm p)]
  · simp [PMF.uniformOfFintype_apply]
  · intro q hq
    have hne : p ≠ commonCircuitSwapEquiv s q := by
      intro heq
      apply hq
      apply (commonCircuitSwapEquiv s).injective
      simpa using heq.symm
    simp [hne]

/-- The flagged finite output: the Boolean is true exactly on common-circuit
success; the second sample is untouched and the first is the spliced one. -/
def outerBeforeInnerOutput [Nonempty K] {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) (p : Coloring M × Coloring N) :
    Bool × (Coloring M × Coloring N) :=
  (if CommonCircuit ι κ C p.1 p.2 then true else false,
    (commonCircuitSwap s p).1, p.2)

lemma outerBeforeInnerOutput_applied_iff [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) (p : Coloring M × Coloring N) :
    (outerBeforeInnerOutput s p).1 = true ↔ CommonCircuit ι κ C p.1 p.2 := by
  by_cases hs : CommonCircuit ι κ C p.1 p.2 <;> simp [outerBeforeInnerOutput, hs]

/-- On success the first output has exactly the second sample's values on the
whole selected common interior. -/
theorem outerBeforeInnerOutput_agree_of_success [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) (p : Coloring M × Coloring N)
    (hs : CommonCircuit ι κ C p.1 p.2) :
    CommonInteriorAgreement ι κ (outerBeforeInnerOutput s p).2.1
      (outerBeforeInnerOutput s p).2.2 := by
  intro k
  simpa only [outerBeforeInnerOutput, commonCircuitSwap, dif_pos hs] using
    commonCircuitSplice_apply_of_mem s hs k

/-- Failure is visible as disagreement on the circuit. -/
theorem outerBeforeInnerOutput_not_agree_of_failure [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) (p : Coloring M × Coloring N)
    (hs : ¬ CommonCircuit ι κ C p.1 p.2) :
    ¬ CommonInteriorAgreement ι κ (outerBeforeInnerOutput s p).2.1
      (outerBeforeInnerOutput s p).2.2 := by
  intro hagree
  apply hs
  intro k hk
  simpa [outerBeforeInnerOutput, commonCircuitSwap, hs] using hagree k

/-- The selected-interior disagreement event is exactly the failure event. -/
theorem outerBeforeInnerOutput_agreement_iff [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) (p : Coloring M × Coloring N) :
    CommonInteriorAgreement ι κ (outerBeforeInnerOutput s p).2.1
      (outerBeforeInnerOutput s p).2.2 ↔ (outerBeforeInnerOutput s p).1 = true := by
  rw [outerBeforeInnerOutput_applied_iff]
  constructor
  · intro hagree
    by_contra hs
    exact outerBeforeInnerOutput_not_agree_of_failure s p hs hagree
  · exact outerBeforeInnerOutput_agree_of_success s p

/-- The first output retains every value outside the selected interior. -/
theorem outerBeforeInnerOutput_first_exterior [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) (p : Coloring M × Coloring N)
    {z : V} (hz : z ∉ Set.range ι) :
    (outerBeforeInnerOutput s p).2.1.1 z = p.1.1 z := by
  by_cases hs : CommonCircuit ι κ C p.1 p.2
  · simpa only [outerBeforeInnerOutput, commonCircuitSwap, dif_pos hs] using
      commonCircuitSplice_apply_of_not_mem s hs hz
  · simp [outerBeforeInnerOutput, commonCircuitSwap, hs]

/-- The full finite common-circuit law on the independent uniform pair. -/
noncomputable def uniformOuterBeforeInnerCoupling [Nonempty K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) (C : Finset K)
    (s : CommonCircuitSpliceSpec M N ι κ C)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    PMF (Bool × (Coloring M × Coloring N)) :=
  (independentColoringCoupling (PMF.uniformOfFintype (Coloring M))
    (PMF.uniformOfFintype (Coloring N))).map (outerBeforeInnerOutput s)

private lemma independent_map_swap [Nonempty K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) (C : Finset K)
    (s : CommonCircuitSpliceSpec M N ι κ C)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (independentColoringCoupling (PMF.uniformOfFintype (Coloring M))
      (PMF.uniformOfFintype (Coloring N))).map (commonCircuitSwap s) =
        independentColoringCoupling (PMF.uniformOfFintype (Coloring M))
          (PMF.uniformOfFintype (Coloring N)) := by
  rw [independentColoringCoupling_uniform]
  exact uniform_map_commonCircuitSwapEquiv s

/-- Exact original first marginal after the common-circuit exchange. -/
@[simp] theorem uniformOuterBeforeInnerCoupling_fst [Nonempty K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) (C : Finset K)
    (s : CommonCircuitSpliceSpec M N ι κ C)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (uniformOuterBeforeInnerCoupling M N ι κ C s).map (fun q => q.2.1) =
      PMF.uniformOfFintype (Coloring M) := by
  classical
  rw [uniformOuterBeforeInnerCoupling, PMF.map_comp]
  have hfun : (fun q => q.2.1) ∘ outerBeforeInnerOutput s =
      Prod.fst ∘ commonCircuitSwap s := by
    funext p
    rfl
  rw [hfun, ← PMF.map_comp, independent_map_swap M N ι κ C s,
    independentColoringCoupling_fst]

/-- The untouched second sample has exactly its original finite uniform law. -/
@[simp] theorem uniformOuterBeforeInnerCoupling_snd [Nonempty K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) (C : Finset K)
    (s : CommonCircuitSpliceSpec M N ι κ C)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (uniformOuterBeforeInnerCoupling M N ι κ C s).map (fun q => q.2.2) =
      PMF.uniformOfFintype (Coloring N) := by
  classical
  rw [uniformOuterBeforeInnerCoupling, PMF.map_comp]
  have hfun : (fun q => q.2.2) ∘ outerBeforeInnerOutput s = Prod.snd := by
    funext p
    rfl
  rw [hfun]
  exact independentColoringCoupling_snd (PMF.uniformOfFintype (Coloring M))
    (PMF.uniformOfFintype (Coloring N))

/-- Successful-interior disagreement has zero probability. -/
theorem uniformOuterBeforeInnerCoupling_success_disagreement_eq_zero [Nonempty K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) (C : Finset K)
    (s : CommonCircuitSpliceSpec M N ι κ C)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (uniformOuterBeforeInnerCoupling M N ι κ C s).toOuterMeasure
      {q | q.1 = true ∧ ¬ CommonInteriorAgreement ι κ q.2.1 q.2.2} = 0 := by
  classical
  rw [uniformOuterBeforeInnerCoupling, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_eq_zero_iff]
  apply Set.disjoint_left.mpr
  intro p hp hbad
  have hs := (outerBeforeInnerOutput_applied_iff s p).mp hbad.1
  exact hbad.2 (outerBeforeInnerOutput_agree_of_success s p hs)

/-- Whole-interior disagreement probability is exactly failure probability. -/
theorem uniformOuterBeforeInnerCoupling_disagreement_eq_failure [Nonempty K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) (C : Finset K)
    (s : CommonCircuitSpliceSpec M N ι κ C)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (uniformOuterBeforeInnerCoupling M N ι κ C s).toOuterMeasure
      {q | ¬ CommonInteriorAgreement ι κ q.2.1 q.2.2} =
    (uniformOuterBeforeInnerCoupling M N ι κ C s).toOuterMeasure
      {q | q.1 = false} := by
  classical
  rw [uniformOuterBeforeInnerCoupling, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext p
  change (¬ CommonInteriorAgreement ι κ (outerBeforeInnerOutput s p).2.1
    (outerBeforeInnerOutput s p).2.2) ↔ (outerBeforeInnerOutput s p).1 = false
  rw [outerBeforeInnerOutput_agreement_iff]
  cases hflag : (outerBeforeInnerOutput s p).1 <;> simp

private lemma outerBeforeInner_coloringAdjacent_symm {z w : ℤ × ℤ}
    (h : ColoringAdjacent z w) : ColoringAdjacent w z := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

private lemma mem_internalBoundary_of_adjacent_not_mem_nested
    {L : Finset (ℤ × ℤ)} {z w : ℤ × ℤ} (hz : z ∈ L) (hw : w ∉ L)
    (hzw : ColoringAdjacent z w) : (⟨z, hz⟩ : L) ∈ internalBoundary L := by
  rw [mem_internalBoundary]
  rcases hzw with h | h | h | h
  · exact Or.inl (by simpa [← h] using hw)
  · refine Or.inr (Or.inr (Or.inl ?_))
    have he : west z = w := by
      apply Prod.ext <;> simp [west, east, Prod.ext_iff] at h ⊢ <;> omega
    simpa [he] using hw
  · exact Or.inr (Or.inl (by simpa [← h] using hw))
  · refine Or.inr (Or.inr (Or.inr ?_))
    have he : south z = w := by
      apply Prod.ext <;> simp [south, north, Prod.ext_iff] at h ⊢ <;> omega
    simpa [he] using hw

/-- The canonical common-circuit specification for three actual nested square
-lattice domains. The common circuit is the literal internal boundary of the
least domain. Avoiding the two larger frozen boundaries is exactly what keeps
that circuit unconstrained before success is revealed. -/
theorem nestedSquareLatticeCommonCircuitSpec
    {L E D : Finset (ℤ × ℤ)} (hLE : L ⊆ E) (hED : E ⊆ D)
    {i j i' j' : ZMod 3}
    (hD : ∀ z : L, (⟨z.1, hED (hLE z.2)⟩ : D) ∉ internalBoundary D)
    (hE : ∀ z : L, (⟨z.1, hLE z.2⟩ : E) ∉ internalBoundary E) :
    CommonCircuitSpliceSpec (squareLatticeModel D i j)
      (squareLatticeModel E i' j')
      (fun z : L => (⟨z.1, hED (hLE z.2)⟩ : D))
      (fun z : L => (⟨z.1, hLE z.2⟩ : E)) (internalBoundary L) where
  injective_left := by
    intro z w h
    apply Subtype.ext
    exact congrArg (fun u : D => u.1) h
  injective_right := by
    intro z w h
    apply Subtype.ext
    exact congrArg (fun u : E => u.1) h
  adj_iff _ _ := Iff.rfl
  mem_circuit_of_left_adj_inside_outside := by
    intro k z hadj hz
    apply mem_internalBoundary_of_adjacent_not_mem_nested k.2 _ hadj
    intro hzL
    apply hz
    exact ⟨⟨z.1, hzL⟩, Subtype.ext rfl⟩
  mem_circuit_of_left_adj_outside_inside := by
    intro k z hadj hz
    apply mem_internalBoundary_of_adjacent_not_mem_nested k.2 _
      (outerBeforeInner_coloringAdjacent_symm hadj)
    intro hzL
    apply hz
    exact ⟨⟨z.1, hzL⟩, Subtype.ext rfl⟩
  mem_circuit_of_right_adj_inside_outside := by
    intro k z hadj hz
    apply mem_internalBoundary_of_adjacent_not_mem_nested k.2 _ hadj
    intro hzL
    apply hz
    exact ⟨⟨z.1, hzL⟩, Subtype.ext rfl⟩
  mem_circuit_of_right_adj_outside_inside := by
    intro k z hadj hz
    apply mem_internalBoundary_of_adjacent_not_mem_nested k.2 _
      (outerBeforeInner_coloringAdjacent_symm hadj)
    intro hzL
    apply hz
    exact ⟨⟨z.1, hzL⟩, Subtype.ext rfl⟩
  mem_circuit_of_frozen_left := fun k hk => (hD k hk).elim
  mem_circuit_of_frozen_right := fun k hk => (hE k hk).elim

/-- All first-colouring information outside the selected common interior. -/
def exteriorColorRestriction {M : FiniteColoringModel V} (ι : K → V)
    (a : Coloring M) : {z : V // z ∉ Set.range ι} → ZMod 3 :=
  fun z => a.1 z.1

/-- The retained exterior/second pair is literally unchanged by the splice. -/
@[simp] theorem outerBeforeInnerOutput_exterior_second [Nonempty K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : K → V} {κ : K → W} {C : Finset K}
    (s : CommonCircuitSpliceSpec M N ι κ C) (p : Coloring M × Coloring N) :
    (exteriorColorRestriction ι (outerBeforeInnerOutput s p).2.1,
      (outerBeforeInnerOutput s p).2.2) =
        (exteriorColorRestriction ι p.1, p.2) := by
  apply Prod.ext
  · funext z
    exact outerBeforeInnerOutput_first_exterior s p z.2
  · rfl

/-- The joint law of the retained first exterior and the whole second sample
is unchanged from the independent product, not merely its two marginals. -/
theorem uniformOuterBeforeInnerCoupling_map_exterior_second [Nonempty K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) (C : Finset K)
    (s : CommonCircuitSpliceSpec M N ι κ C)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (uniformOuterBeforeInnerCoupling M N ι κ C s).map
      (fun q => (exteriorColorRestriction ι q.2.1, q.2.2)) =
    (independentColoringCoupling (PMF.uniformOfFintype (Coloring M))
      (PMF.uniformOfFintype (Coloring N))).map
        (fun p => (exteriorColorRestriction ι p.1, p.2)) := by
  classical
  rw [uniformOuterBeforeInnerCoupling, PMF.map_comp]
  congr 1
  funext p
  exact outerBeforeInnerOutput_exterior_second s p

/-- Cross-factorization of every real observable of the retained first
exterior against every real observable of the second sampled configuration. -/
theorem uniformOuterBeforeInnerCoupling_expect_exterior_mul [Nonempty K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) (C : Finset K)
    (s : CommonCircuitSpliceSpec M N ι κ C)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (G : ({z : V // z ∉ Set.range ι} → ZMod 3) → ℝ)
    (F : Coloring N → ℝ) :
    Coupling.expect (uniformOuterBeforeInnerCoupling M N ι κ C s)
      (fun q => G (exteriorColorRestriction ι q.2.1) * F q.2.2) =
    Coupling.expect (PMF.uniformOfFintype (Coloring M))
      (fun a => G (exteriorColorRestriction ι a)) *
        Coupling.expect (PMF.uniformOfFintype (Coloring N)) F := by
  classical
  rw [uniformOuterBeforeInnerCoupling]
  calc
    Coupling.expect
        ((independentColoringCoupling (PMF.uniformOfFintype (Coloring M))
          (PMF.uniformOfFintype (Coloring N))).map (outerBeforeInnerOutput s))
        (fun q => G (exteriorColorRestriction ι q.2.1) * F q.2.2) =
      Coupling.expect (independentColoringCoupling
        (PMF.uniformOfFintype (Coloring M)) (PMF.uniformOfFintype (Coloring N)))
        (fun p => G (exteriorColorRestriction ι (outerBeforeInnerOutput s p).2.1) *
          F (outerBeforeInnerOutput s p).2.2) := by
            exact (Coupling.expect_comp_of_map
              (independentColoringCoupling (PMF.uniformOfFintype (Coloring M))
                (PMF.uniformOfFintype (Coloring N)))
              ((independentColoringCoupling (PMF.uniformOfFintype (Coloring M))
                (PMF.uniformOfFintype (Coloring N))).map (outerBeforeInnerOutput s))
              (outerBeforeInnerOutput s) rfl
              (fun q => G (exteriorColorRestriction ι q.2.1) * F q.2.2)).symm
    _ = Coupling.expect (independentColoringCoupling
        (PMF.uniformOfFintype (Coloring M)) (PMF.uniformOfFintype (Coloring N)))
        (fun p => G (exteriorColorRestriction ι p.1) * F p.2) := by
          congr 1
          funext p
          have hp := congrArg Prod.fst (outerBeforeInnerOutput_exterior_second s p)
          change exteriorColorRestriction ι (outerBeforeInnerOutput s p).2.1 =
            exteriorColorRestriction ι p.1 at hp
          rw [hp]
          rfl
    _ = _ := independentColoringCoupling_expect_mul
      (PMF.uniformOfFintype (Coloring M)) (PMF.uniformOfFintype (Coloring N))
      (fun a => G (exteriorColorRestriction ι a)) F

/-- The actual adaptive outer-before-inner finite square-lattice coupling.
The outer law is explored by `τ` and resampled before the smaller-domain law
is sampled; only then is the compatible common-circuit exchange applied. -/
noncomputable def squareLatticeOuterBeforeInnerCoupling
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') {H J : Type*} [Fintype J]
    (obs : H → J → D) (τ : Coloring (squareLatticeModel D i j) → H)
    [Nonempty K] (ι : K → D) (κ : K → E) (C : Finset K)
    (s : CommonCircuitSpliceSpec (squareLatticeModel D i j)
      (squareLatticeModel E i' j') ι κ C) :
    PMF (Bool × (Coloring (squareLatticeModel D i j) ×
      Coloring (squareLatticeModel E i' j'))) := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  let _ : Nonempty (Coloring (squareLatticeModel E i' j')) :=
    squareLatticeColoringNonempty E hi'j'
  exact (squareLatticePairAdaptiveExplorationCoupling D E hij hi'j' obs τ).map
    (outerBeforeInnerOutput s)

/-- The larger-domain marginal is exact after adaptive exploration, mixture,
and the common-circuit splice. -/
@[simp] theorem squareLatticeOuterBeforeInnerCoupling_fst
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') {H J : Type*} [Fintype J]
    (obs : H → J → D) (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule obs τ)
    [Nonempty K] (ι : K → D) (κ : K → E) (C : Finset K)
    (s : CommonCircuitSpliceSpec (squareLatticeModel D i j)
      (squareLatticeModel E i' j') ι κ C) :
    (squareLatticeOuterBeforeInnerCoupling D E hij hi'j' obs τ ι κ C s).map
      (fun q => q.2.1) = squareLatticeUniformLaw D hij := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  let _ : Nonempty (Coloring (squareLatticeModel E i' j')) :=
    squareLatticeColoringNonempty E hi'j'
  rw [squareLatticeOuterBeforeInnerCoupling,
    squareLatticePairAdaptiveExplorationCoupling_eq_independent D E hij hi'j' obs τ hτ]
  exact uniformOuterBeforeInnerCoupling_fst _ _ _ _ _ _

/-- The smaller-domain marginal is exactly its original proper-colouring law. -/
@[simp] theorem squareLatticeOuterBeforeInnerCoupling_snd
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') {H J : Type*} [Fintype J]
    (obs : H → J → D) (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule obs τ)
    [Nonempty K] (ι : K → D) (κ : K → E) (C : Finset K)
    (s : CommonCircuitSpliceSpec (squareLatticeModel D i j)
      (squareLatticeModel E i' j') ι κ C) :
    (squareLatticeOuterBeforeInnerCoupling D E hij hi'j' obs τ ι κ C s).map
      (fun q => q.2.2) = squareLatticeUniformLaw E hi'j' := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  let _ : Nonempty (Coloring (squareLatticeModel E i' j')) :=
    squareLatticeColoringNonempty E hi'j'
  rw [squareLatticeOuterBeforeInnerCoupling,
    squareLatticePairAdaptiveExplorationCoupling_eq_independent D E hij hi'j' obs τ hτ]
  exact uniformOuterBeforeInnerCoupling_snd _ _ _ _ _ _

/-- Actual square-lattice joint retained-exterior/second law: it is the same
as under the original independent outer/inner product. -/
theorem squareLatticeOuterBeforeInnerCoupling_map_exterior_second
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') {H J : Type*} [Fintype J]
    (obs : H → J → D) (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule obs τ)
    [Nonempty K] (ι : K → D) (κ : K → E) (C : Finset K)
    (s : CommonCircuitSpliceSpec (squareLatticeModel D i j)
      (squareLatticeModel E i' j') ι κ C) :
    (squareLatticeOuterBeforeInnerCoupling D E hij hi'j' obs τ ι κ C s).map
      (fun q => (exteriorColorRestriction ι q.2.1, q.2.2)) =
    (independentColoringCoupling (squareLatticeUniformLaw D hij)
      (squareLatticeUniformLaw E hi'j')).map
        (fun p => (exteriorColorRestriction ι p.1, p.2)) := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  let _ : Nonempty (Coloring (squareLatticeModel E i' j')) :=
    squareLatticeColoringNonempty E hi'j'
  rw [squareLatticeOuterBeforeInnerCoupling,
    squareLatticePairAdaptiveExplorationCoupling_eq_independent D E hij hi'j' obs τ hτ]
  exact uniformOuterBeforeInnerCoupling_map_exterior_second _ _ _ _ _ _

/-- The exact finite exterior-independence relation survives the splice. -/
theorem squareLatticeOuterBeforeInnerCoupling_expect_exterior_mul
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') {H J : Type*} [Fintype J]
    (obs : H → J → D) (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule obs τ)
    [Nonempty K] (ι : K → D) (κ : K → E) (C : Finset K)
    (s : CommonCircuitSpliceSpec (squareLatticeModel D i j)
      (squareLatticeModel E i' j') ι κ C)
    (G : ({z : D // z ∉ Set.range ι} → ZMod 3) → ℝ)
    (F : Coloring (squareLatticeModel E i' j') → ℝ) :
    Coupling.expect (squareLatticeOuterBeforeInnerCoupling
      D E hij hi'j' obs τ ι κ C s)
      (fun q => G (exteriorColorRestriction ι q.2.1) * F q.2.2) =
    Coupling.expect (squareLatticeUniformLaw D hij)
      (fun a => G (exteriorColorRestriction ι a)) *
        Coupling.expect (squareLatticeUniformLaw E hi'j') F := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  let _ : Nonempty (Coloring (squareLatticeModel E i' j')) :=
    squareLatticeColoringNonempty E hi'j'
  rw [squareLatticeOuterBeforeInnerCoupling,
    squareLatticePairAdaptiveExplorationCoupling_eq_independent D E hij hi'j' obs τ hτ]
  exact uniformOuterBeforeInnerCoupling_expect_exterior_mul _ _ _ _ _ _ _ _

/-- The exact finite success/disagreement relation on the actual nested
square-lattice laws. -/
theorem squareLatticeOuterBeforeInnerCoupling_disagreement_eq_failure
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') {H J : Type*} [Fintype J]
    (obs : H → J → D) (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule obs τ)
    [Nonempty K] (ι : K → D) (κ : K → E) (C : Finset K)
    (s : CommonCircuitSpliceSpec (squareLatticeModel D i j)
      (squareLatticeModel E i' j') ι κ C) :
    (squareLatticeOuterBeforeInnerCoupling D E hij hi'j' obs τ ι κ C s).toOuterMeasure
      {q | ¬ CommonInteriorAgreement ι κ q.2.1 q.2.2} =
    (squareLatticeOuterBeforeInnerCoupling D E hij hi'j' obs τ ι κ C s).toOuterMeasure
      {q | q.1 = false} := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  let _ : Nonempty (Coloring (squareLatticeModel E i' j')) :=
    squareLatticeColoringNonempty E hi'j'
  rw [squareLatticeOuterBeforeInnerCoupling,
    squareLatticePairAdaptiveExplorationCoupling_eq_independent D E hij hi'j' obs τ hτ]
  exact uniformOuterBeforeInnerCoupling_disagreement_eq_failure _ _ _ _ _ _

/-- No successful sample disagrees on the selected common interior. -/
theorem squareLatticeOuterBeforeInnerCoupling_success_disagreement_eq_zero
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') {H J : Type*} [Fintype J]
    (obs : H → J → D) (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule obs τ)
    [Nonempty K] (ι : K → D) (κ : K → E) (C : Finset K)
    (s : CommonCircuitSpliceSpec (squareLatticeModel D i j)
      (squareLatticeModel E i' j') ι κ C) :
    (squareLatticeOuterBeforeInnerCoupling D E hij hi'j' obs τ ι κ C s).toOuterMeasure
      {q | q.1 = true ∧ ¬ CommonInteriorAgreement ι κ q.2.1 q.2.2} = 0 := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  let _ : Nonempty (Coloring (squareLatticeModel E i' j')) :=
    squareLatticeColoringNonempty E hi'j'
  rw [squareLatticeOuterBeforeInnerCoupling,
    squareLatticePairAdaptiveExplorationCoupling_eq_independent D E hij hi'j' obs τ hτ]
  exact uniformOuterBeforeInnerCoupling_success_disagreement_eq_zero _ _ _ _ _ _

end
end SquareIce.RaySpinka
