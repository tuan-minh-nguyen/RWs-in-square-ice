import SquareIce.Probability.RaySpinkaCor43GenuineProbability

set_option warningAsError true

/-!
# Source-domain geometry for the genuine Corollary-4.3 return stage

This module instantiates the bounded return estimate on the actual nested
`D' ⊆ D ⊆ D_i'` geometry of Ray--Spinka (4.8). The small test box is
`Λ_{2^(s-a)}`, the outer annulus box is `Λ_{2^(s+1)}`, and the native current
zero-boundary domain is required not to contain that outer box. The returned
loop-count bound is `C*(a+1)` and one common surviving fibre of depth
`C*(a+1)+2` suffices for every corrected return window.

The observation-box statement is deliberately separate. Corollary 4.3 alone
only finds a circuit inside the test box. A circuit contains `Q_r` when its
return-index domain passes the final dyadic scale gate. We expose exactly
that gate and the resulting whole-box common-splice consumer; we do not infer
it from target containment or from the initial prescale alone.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Cor43SourceGeometry

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.Cor43GenuineProbability
open LoopGeometry

noncomputable section

local instance sourceGeometryPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- The three actual certified circuit geometries in RS (4.8). In the
source's order they are `D_i'`, `D_{i+1}'`, and `D_{i+1}`. -/
structure DomainData (v : ℤ × ℤ) (K a s : ℕ) where
  oldPrime : LoopGeometry v
  newPrime : LoopGeometry v
  current : LoopGeometry v
  loss : BoundedLossGeometry v a s oldPrime.enclosed newPrime.enclosed current.enclosed
  oldExponent : enclosedDyadicExponent oldPrime.enclosed v = s
  largeTest : K ≤ 2 ^ (s - a)
  one_le_a : 1 ≤ a
  a_le_s : a ≤ s

/-- `Λ_k` with `k = 2^(s-a)`, the Corollary-4.3 test box. -/
def testBox (_G : DomainData v K a s) : Finset (ℤ × ℤ) :=
  vertexBox v (2 ^ (s - a))

/-- `Λ_{Δk}` with `Δ = 2^(a+1)`. -/
def annulusOuterBox (_G : DomainData v K a s) : Finset (ℤ × ℤ) :=
  vertexBox v (2 ^ (s + 1))

/-- The uniform outside-loop bound `b = C log₂ Δ = C*(a+1)`. -/
def loopCountBound (_G : DomainData v K a s) (C : ℕ) : ℕ := C * (a + 1)

/-- A single fibre deep enough for all bounded corrected return windows. -/
def returnDepth (G : DomainData v K a s) (C : ℕ) : ℕ := loopCountBound G C + 2

/-- The natural observation constant `C₀ = 2^a`. -/
def observationConstant (_G : DomainData v K a s) : ℕ := 2 ^ a

/-- The literal finite square observation region. -/
def observationBox (v : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) := vertexBox v r

lemma two_pow_ge_two_of_one_le {a : ℕ} (ha : 1 ≤ a) : 2 ≤ 2 ^ a := by
  have h := Nat.pow_le_pow_right (by omega : 0 < 2) ha
  simpa using h

lemma observationConstant_ge_two (G : DomainData v K a s) :
    2 ≤ observationConstant G := by
  exact two_pow_ge_two_of_one_le G.one_le_a

lemma delta_ge_two (_G : DomainData v K a s) : 2 ≤ 2 ^ (a + 1) := by
  exact two_pow_ge_two_of_one_le (by omega)

/-- Exact dyadic aspect-ratio arithmetic: `Δ*k = 2^(s+1)`. -/
lemma delta_mul_testRadius (G : DomainData v K a s) :
    2 ^ (a + 1) * 2 ^ (s - a) = 2 ^ (s + 1) := by
  rw [← pow_add]
  congr 1
  have hle := G.a_le_s
  omega

lemma current_contains_testBox (G : DomainData v K a s) :
    testBox G ⊆ G.current.enclosed := G.loss.1.trans G.loss.2.1

/-- This is precisely `D not containing Λ_{Δk}`, transported through
`D ⊆ D_i'`. -/
lemma current_not_contains_annulusOuterBox (G : DomainData v K a s) :
    ¬ annulusOuterBox G ⊆ G.current.enclosed := by
  intro hsub
  apply G.loss.2.2.2
  exact hsub.trans G.loss.2.2.1

/-- All source-shape premises for Corollary 4.3 in one checked statement:
`K ≤ k`, `2 ≤ Δ`, `Λ_k ⊂ D`, `D` omits `Λ_{Δk}`, and `Δ*k` is the
outer box above. -/
theorem cor43_source_hypotheses (G : DomainData v K a s) :
    K ≤ 2 ^ (s - a) ∧ 2 ≤ 2 ^ (a + 1) ∧
      testBox G ⊆ G.current.enclosed ∧
      ¬ annulusOuterBox G ⊆ G.current.enclosed ∧
      2 ^ (a + 1) * 2 ^ (s - a) = 2 ^ (s + 1) :=
  ⟨G.largeTest, delta_ge_two G, current_contains_testBox G,
    current_not_contains_annulusOuterBox G, delta_mul_testRadius G⟩

/-- The original large prescale box is enclosed in `D_i'`; the final `¬D`
condition above is not confused with this positive nesting statement. -/
lemma oldPrime_contains_prescaleBox (G : DomainData v K a s) :
    vertexBox v (2 ^ s) ⊆ G.oldPrime.enclosed := by
  have hzero : vertexBox v (2 ^ 0) ⊆ G.oldPrime.enclosed := by
    apply (vertexBox_subset_vertexBox v
      (Nat.pow_le_pow_right (by omega) (Nat.zero_le (s - a)))).trans
      (G.loss.1.trans (G.loss.2.1.trans G.loss.2.2.1))
  have hbox := vertexBox_enclosedDyadicExponent (D := G.oldPrime.enclosed) (v := v) hzero
  simpa only [G.oldExponent] using hbox

lemma new_exponent_bounds (G : DomainData v K a s) :
    s - a ≤ enclosedDyadicExponent G.current.enclosed v ∧
      enclosedDyadicExponent G.current.enclosed v ≤ s :=
  G.loss.newExponent_bounds G.oldExponent

lemma current_decrement_le (G : DomainData v K a s) :
    dyadicRadiusDecrement G.oldPrime.enclosed G.current.enclosed v ≤ a :=
  G.loss.decrement_le G.oldExponent

/-- The initial gate `2^s ≥ C₀*r` makes the bounded-low-index test region
contain the actual observation box. -/
lemma observationBox_subset_testBox (G : DomainData v K a s) {r : ℕ}
    (hgate : observationConstant G * r ≤ 2 ^ s) :
    observationBox v r ⊆ testBox G := by
  apply vertexBox_subset_vertexBox v
  have hle := G.a_le_s
  have hmul : 2 ^ a * r ≤ 2 ^ a * 2 ^ (s - a) := by
    calc
      2 ^ a * r ≤ 2 ^ s := hgate
      _ = 2 ^ a * 2 ^ (s - a) := by
        rw [← pow_add]
        congr 1
        omega
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma observationBox_subset_newPrime (G : DomainData v K a s) {r : ℕ}
    (hgate : observationConstant G * r ≤ 2 ^ s) :
    observationBox v r ⊆ G.newPrime.enclosed :=
  (observationBox_subset_testBox G hgate).trans G.loss.1

lemma observationBox_subset_current (G : DomainData v K a s) {r : ℕ}
    (hgate : observationConstant G * r ≤ 2 ^ s) :
    observationBox v r ⊆ G.current.enclosed :=
  (observationBox_subset_testBox G hgate).trans (current_contains_testBox G)

/-- Every corrected return window up to the source outside-loop bound fits in
one fibre of depth `returnDepth`. -/
theorem returnDepth_spec (G : DomainData v K a s) (C : ℕ) :
    ∀ j ≤ loopCountBound G C, zeroHeightWalkLength j ≤ returnDepth G C := by
  intro j hj
  have hlen := zeroHeightWalkLength_le_add_two j
  unfold returnDepth
  omega

/-- **Actual source-domain application of the existing global return bound.**
The sole statistical premise is the global bounded loop-count event on one
common surviving fibre, never a uniform lower bound for each fixed index. -/
theorem probability_sourceDomain_boundedGood_exactZeroFirstInside_uniform_lower
    (G : DomainData v K a s) (C : ℕ)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n : ℕ)
    (hdepth : ∀ j ≤ loopCountBound G C, zeroHeightWalkLength j ≤ n)
    (hgeom : StoppedHistoryGeometry G.current a0 ha 0 h0 n)
    [Fintype (SurvivingExtension G.current a0 0 h0 n)]
    [Nonempty (SurvivingExtension G.current a0 0 h0 n)]
    (hgood : 1 / 2 ≤ Coupling.probability (survivingUniformLaw G.current a0 0 h0 n)
      {h | BoundedGoodCor43History (testBox G) (loopCountBound G C)
        (stageHistory (testBox G) G.current a0 0 h0 n h.1)}) :
    1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      Coupling.probability (survivingUniformLaw G.current a0 0 h0 n)
        {h | BoundedGoodCor43History (testBox G) (loopCountBound G C)
            (stageHistory (testBox G) G.current a0 0 h0 n h.1) ∧
          HasExactZeroFirstInside (testBox G) G.current a0 h0 n h} :=
  probability_boundedGood_exactZeroFirstInside_uniform_lower
    (testBox G) G.current a0 ha h0 n (loopCountBound G C) hdepth hgeom hgood

/-- Depth-specialized form: `C*(a+1)+2` is the only surviving-fibre length
needed by the source-domain return estimate. -/
theorem probability_sourceDomain_returnDepth_exactZeroFirstInside_uniform_lower
    (G : DomainData v K a s) (C : ℕ)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    (hgeom : StoppedHistoryGeometry G.current a0 ha 0 h0 (returnDepth G C))
    [Fintype (SurvivingExtension G.current a0 0 h0 (returnDepth G C))]
    [Nonempty (SurvivingExtension G.current a0 0 h0 (returnDepth G C))]
    (hgood : 1 / 2 ≤ Coupling.probability
      (survivingUniformLaw G.current a0 0 h0 (returnDepth G C))
      {h | BoundedGoodCor43History (testBox G) (loopCountBound G C)
        (stageHistory (testBox G) G.current a0 0 h0 (returnDepth G C) h.1)}) :
    1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      Coupling.probability (survivingUniformLaw G.current a0 0 h0 (returnDepth G C))
        {h | BoundedGoodCor43History (testBox G) (loopCountBound G C)
            (stageHistory (testBox G) G.current a0 0 h0 (returnDepth G C) h.1) ∧
          HasExactZeroFirstInside (testBox G) G.current a0 h0 (returnDepth G C) h} :=
  probability_sourceDomain_boundedGood_exactZeroFirstInside_uniform_lower G
    C a0 ha h0 (returnDepth G C) (returnDepth_spec G C) hgeom hgood

/-- The final-scale observation gate on the revealed domain history. Its
index is the source parity-corrected return index, not an arbitrary later
point and not merely the target certificate. -/
def ReturnScaleGate (Q : Finset (ℤ × ℤ)) {B : Finset (ℤ × ℤ)} (j : ℕ)
    (hist : EssentialHistory B) : Prop :=
  ∀ D, hist.domains[zeroHeightWalkLength j - 1]? = some D → Q ⊆ D

/-- A first-inside exact-zero loop with the observation region genuinely
contained in its enclosed domain. -/
def HasExactZeroFirstInsideEnclosing (Q B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (n : ℕ)
    (h : SurvivingExtension γ a 0 h0 n) : Prop :=
  ∃ i δ, Cor43.firstInsideZeroModSixIndex? B
      (genuineEssentialTrace n (interiorRoot γ a 0 h0 h.1)) = some i ∧
    (genuineEssentialTrace n (interiorRoot γ a 0 h0 h.1))[i]? = some δ ∧
      δ.height = 0 ∧ Q ⊆ δ.certificate.enclosed

/-- **Whole-observation-box native consumer.** The final-scale gate is an
additional geometric input; unlike target-only recertification, it yields
height and three-colouring agreement at every point of `Q`. -/
theorem exists_commonZeroHeightPair_observation_of_exactZeroFirstInsideEnclosing
    (Q B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (n : ℕ)
    (h : SurvivingExtension γ a 0 h0 n)
    (hs : HasExactZeroFirstInsideEnclosing Q B γ a h0 n h)
    (h' : ℤ × ℤ → ℤ)
    (hdom : ∀ z ∈ γ.enclosed, |h' z| ≤ |extendedHeight γ h.1 z|) :
    ∃ new : AdaptiveLoopState v, Q ⊆ new.unprimed ∧
      CommonZeroHeightLoop new (extendedHeight γ h.1) h' ∧
      ∀ z ∈ Q,
        (commonZeroHeightPair new (extendedHeight γ h.1) h').1 z =
          (commonZeroHeightPair new (extendedHeight γ h.1) h').2 z ∧
        (((commonZeroHeightPair new (extendedHeight γ h.1) h').1 z : ℤ) : ZMod 3) =
          (((commonZeroHeightPair new (extendedHeight γ h.1) h').2 z : ℤ) : ZMod 3) := by
  obtain ⟨i, δ, _hindex, hget, hδ, hQδ⟩ := hs
  have hδmem : δ ∈ genuineEssentialTrace n (interiorRoot γ a 0 h0 h.1) := by
    obtain ⟨hi, hδeq⟩ := List.getElem?_eq_some_iff.mp hget
    exact List.mem_iff_getElem.mpr ⟨i, hi, hδeq⟩
  have hsub : δ.certificate.enclosed ⊆ γ.enclosed :=
    (genuineEssentialTrace_spec n (interiorRoot γ a 0 h0 h.1)).2.1 δ hδmem
  have hdom' : ∀ z ∈ δ.certificate.circuit,
      |h' z| ≤ |extendedHeight γ h.1 z| := by
    intro z hz
    exact hdom z (hsub (δ.certificate.circuit_subset z hz))
  have hcommon := commonZeroHeightLoop_essentialZero_of_abs_le δ hδ hdom'
  refine ⟨essentialZeroAdaptiveState δ, hQδ, hcommon, ?_⟩
  intro z hz
  exact ⟨commonZeroHeightPair_agree_of_mem hcommon (hQδ hz),
    commonZeroHeightPair_color_agree_of_mem hcommon (hQδ hz)⟩

end
end SquareIce.RaySpinka.Cor43SourceGeometry


namespace SquareIce.RaySpinka.Cor43SourceGeometry

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.Cor43GenuineProbability
open LoopGeometry

open scoped BigOperators ENNReal

noncomputable section

local instance sourceScalePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- The exact bounded loop-count history together with the final scale gate at
its corrected return index. -/
def GoodScaleCor43History (Q B : Finset (ℤ × ℤ)) (j : ℕ)
    (hist : EssentialHistory B) : Prop :=
  GoodCor43History B j hist ∧ ReturnScaleGate Q j hist

/-- One global union of scale-protected loop-count histories. -/
def BoundedGoodScaleCor43History (Q B : Finset (ℤ × ℤ)) (b : ℕ)
    (hist : EssentialHistory B) : Prop :=
  ∃ j, j ≤ b ∧ GoodScaleCor43History Q B j hist

/-- Index-retaining successful return with whole-observation enclosure. -/
def HasExactZeroFirstInsideAtReturnEnclosing
    (Q B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (n j : ℕ)
    (h : SurvivingExtension γ a 0 h0 n) : Prop :=
  ∃ δ, Cor43.firstInsideZeroModSixIndex? B
      (genuineEssentialTrace n (interiorRoot γ a 0 h0 h.1)) =
        some (zeroHeightWalkLength j - 1) ∧
    (genuineEssentialTrace n (interiorRoot γ a 0 h0 h.1))[
      zeroHeightWalkLength j - 1]? = some δ ∧
      δ.height = 0 ∧ Q ⊆ δ.certificate.enclosed

private lemma exactZeroAtReturnEnclosing_of_goodScale_of_prefixWalkReturn
    (Q B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (n j k : ℕ) (hk : 2 * k = zeroHeightWalkLength j) (hkn : 2 * k ≤ n)
    (h : SurvivingExtension γ a 0 h0 n)
    (hg : GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1))
    (hr : walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0) :
    HasExactZeroFirstInsideAtReturnEnclosing Q B γ a h0 n j h := by
  let root := interiorRoot γ a 0 h0 h.1
  let L := genuineEssentialTrace n root
  have hsurv : L.length = n := h.2
  have hlen : 2 * k ≤ L.length := by omega
  have hchain : List.IsChain EssentialLoopStep (root :: L) :=
    genuineEssentialTrace_isChain n root
  have hzero : walkEndpoint (Cor43.essentialWalkChoices
      (Cor43.essentialSignSequence root L) (2 * k)) = 0 := hr
  have hreturn : ((root :: L)[2 * k]?.map EssentialLoopDatum.height) = some 0 :=
    Cor43.traceHeight_eq_zero_of_walkEndpoint hchain rfl (2 * k) hlen hzero
  obtain ⟨δ, hindex, hget, _hinside, hδ⟩ :=
    Cor43.exists_firstInsideZeroModSix_eq_zero_of_return
      (genuineDomainTrace_nested n root) hg.1.1 hchain hg.1.2 hk hreturn
  change Cor43.firstInsideZeroModSixIndex? B L = some (2 * k - 1) at hindex
  change L[2 * k - 1]? = some δ at hget
  have hQ : Q ⊆ δ.certificate.enclosed := by
    apply hg.2 δ.certificate.enclosed
    change (essentialDomains L)[zeroHeightWalkLength j - 1]? =
      some δ.certificate.enclosed
    rw [← hk]
    simp only [essentialDomains, List.getElem?_map]
    rw [show L[2 * k - 1]? = some δ from hget]
    rfl
  exact ⟨δ, by simpa only [hk] using hindex, by simpa only [hk] using hget, hδ, hQ⟩

private lemma probability_eq_expect_ite_source {α : Type*} [Fintype α]
    (μ : PMF α) (S : Set α) :
    Coupling.probability μ S = Coupling.expect μ (fun x => if x ∈ S then 1 else 0) := by
  classical
  unfold Coupling.probability Coupling.expect
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases hx : x ∈ S <;> simp [hx]

/-- The fair multiply-and-return identity now carries the scale gate as part of
the actual revealed history observable. -/
private lemma probability_goodScale_mul_prefixWalkReturn
    (Q B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n j k : ℕ) (hkn : 2 * k ≤ n)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 n)
    [Fintype (SurvivingExtension γ a 0 h0 n)]
    [Nonempty (SurvivingExtension γ a 0 h0 n)] :
    Coupling.probability (survivingUniformLaw γ a 0 h0 n)
      {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1) ∧
        walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0} =
      Coupling.probability (survivingUniformLaw γ a 0 h0 n)
        {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1)} *
          walkReturnProbability k := by
  classical
  let μ := survivingUniformLaw γ a 0 h0 n
  let G : EssentialHistory B → ℝ := fun hist =>
    if GoodScaleCor43History Q B j hist then 1 else 0
  rw [probability_eq_expect_ite_source]
  calc
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a 0 h0 n h.1) *
        if walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0
          then 1 else 0) := by
      apply congrArg (Coupling.expect μ)
      funext h
      by_cases hg : GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1) <;>
        by_cases hr : walkEndpoint
          (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0 <;>
          simp [G, hg, hr]
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a 0 h0 n h.1)) *
        walkReturnProbability k :=
      survivingUniformLaw_history_mul_prefixWalkReturn B γ a ha 0 h0 n k hkn hgeom G
    _ = Coupling.probability μ
        {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1)} *
          walkReturnProbability k := by
      rw [probability_eq_expect_ite_source]
      apply congrArg (fun X => X * walkReturnProbability k)
      apply congrArg (Coupling.expect μ)
      funext h
      by_cases hg : GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1) <;>
        simp [G, hg]

/-- Fixed-index product estimate for the return-index observation enclosure.
No positive probability is assumed for this exact-index history. -/
theorem probability_goodScale_exactZeroAtReturnEnclosing_mul_lower
    (Q B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n j k : ℕ)
    (hk : 2 * k = zeroHeightWalkLength j) (hkn : 2 * k ≤ n)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 n)
    [Fintype (SurvivingExtension γ a 0 h0 n)]
    [Nonempty (SurvivingExtension γ a 0 h0 n)] :
    Coupling.probability (survivingUniformLaw γ a 0 h0 n)
        {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1)} /
        (2 * Real.sqrt (zeroHeightWalkLength j)) ≤
      Coupling.probability (survivingUniformLaw γ a 0 h0 n)
        {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1) ∧
          HasExactZeroFirstInsideAtReturnEnclosing Q B γ a h0 n j h} := by
  let μ := survivingUniformLaw γ a 0 h0 n
  have hreturn := probability_goodScale_mul_prefixWalkReturn Q B γ a ha h0 n j k hkn hgeom
  have hret := walkReturnProbability_ge_inv_two_sqrt_of_le
    (k := k) (B := zeroHeightWalkLength j)
    (by have hpos := zeroHeightWalkLength_pos j
        rw [← hk] at hpos
        omega)
    (by rw [← hk]; omega)
  have hnonneg : 0 ≤ Coupling.probability μ
      {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1)} :=
    Coupling.probability_nonneg μ _
  have hmono : Coupling.probability μ
      {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1) ∧
        walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0} ≤
      Coupling.probability μ
      {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1) ∧
        HasExactZeroFirstInsideAtReturnEnclosing Q B γ a h0 n j h} := by
    apply Coupling.probability_mono
    intro h hh
    exact ⟨hh.1, exactZeroAtReturnEnclosing_of_goodScale_of_prefixWalkReturn
      Q B γ a h0 n j k hk hkn h hh.1 hh.2⟩
  calc
    Coupling.probability μ
        {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1)} /
        (2 * Real.sqrt (zeroHeightWalkLength j)) =
      Coupling.probability μ
        {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1)} *
        (1 / (2 * Real.sqrt (zeroHeightWalkLength j))) := by ring
    _ ≤ Coupling.probability μ
        {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1)} *
        walkReturnProbability k := mul_le_mul_of_nonneg_left hret hnonneg
    _ = Coupling.probability μ
        {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1) ∧
          walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0} :=
      hreturn.symm
    _ ≤ _ := hmono

end
end SquareIce.RaySpinka.Cor43SourceGeometry


namespace SquareIce.RaySpinka.Cor43SourceGeometry

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.Cor43GenuineProbability
open LoopGeometry

open scoped BigOperators ENNReal

noncomputable section

local instance sourceScaleSumPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

private lemma probability_eq_sum_of_scale_partition {α : Type*} [Fintype α]
    (μ : PMF α) (S : ℕ → Set α) (U : Set α) (b : ℕ)
    (hmem : ∀ h, h ∈ U ↔ ∃ j ≤ b, h ∈ S j)
    (hdisjoint : ∀ h i j, i ≠ j → h ∈ S i → h ∈ S j → False) :
    Coupling.probability μ U = ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (S j) := by
  classical
  unfold Coupling.probability
  calc
    (∑ h, U.indicator (fun x => (μ x).toReal) h) =
        ∑ h, ∑ j ∈ Finset.range (b + 1), (S j).indicator (fun x => (μ x).toReal) h := by
      apply Finset.sum_congr rfl
      intro h _hh
      by_cases hU : h ∈ U
      · obtain ⟨j, hj, hSj⟩ := (hmem h).mp hU
        rw [Set.indicator_of_mem hU]
        rw [Finset.sum_eq_single j]
        · rw [Set.indicator_of_mem hSj]
        · intro j' hj' hne
          have hnSj : h ∉ S j' := by
            intro hSj'
            exact hdisjoint h j j' (Ne.symm hne) hSj hSj'
          rw [Set.indicator_of_notMem hnSj _]
        · intro hj'
          exfalso
          apply hj'
          exact Finset.mem_range.mpr (by omega)
      · have hnone : ∀ j ∈ Finset.range (b + 1), h ∉ S j := by
          intro j hj hSj
          apply hU
          apply (hmem h).mpr
          exact ⟨j, by have hjb := Finset.mem_range.mp hj; omega, hSj⟩
        rw [Set.indicator_of_notMem hU _]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        rw [Set.indicator_of_notMem (hnone j hj) _]
    _ = ∑ j ∈ Finset.range (b + 1), ∑ h, (S j).indicator (fun x => (μ x).toReal) h :=
      Finset.sum_comm

/-- **Global loop-count-plus-final-scale return estimate.** The protected
histories are summed once as a disjoint union. Forgetting only the retained
return index gives the actual first-inside exact-zero event whose circuit
contains `Q`. -/
theorem probability_boundedGoodScale_exactZeroFirstInsideEnclosing_uniform_lower
    (Q B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ)
    (hdepth : ∀ j ≤ b, zeroHeightWalkLength j ≤ n)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 n)
    [Fintype (SurvivingExtension γ a 0 h0 n)]
    [Nonempty (SurvivingExtension γ a 0 h0 n)]
    (hprotected : 1 / 2 ≤ Coupling.probability (survivingUniformLaw γ a 0 h0 n)
      {h | BoundedGoodScaleCor43History Q B b (stageHistory B γ a 0 h0 n h.1)}) :
    1 / (4 * Real.sqrt (b + 2)) ≤
      Coupling.probability (survivingUniformLaw γ a 0 h0 n)
        {h | BoundedGoodScaleCor43History Q B b (stageHistory B γ a 0 h0 n h.1) ∧
          HasExactZeroFirstInsideEnclosing Q B γ a h0 n h} := by
  classical
  let μ := survivingUniformLaw γ a 0 h0 n
  let U : Set (SurvivingExtension γ a 0 h0 n) :=
    {h | BoundedGoodScaleCor43History Q B b (stageHistory B γ a 0 h0 n h.1)}
  let S : ℕ → Set (SurvivingExtension γ a 0 h0 n) := fun j =>
    {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1)}
  let SZ : ℕ → Set (SurvivingExtension γ a 0 h0 n) := fun j =>
    {h | GoodScaleCor43History Q B j (stageHistory B γ a 0 h0 n h.1) ∧
      HasExactZeroFirstInsideAtReturnEnclosing Q B γ a h0 n j h}
  let UZ : Set (SurvivingExtension γ a 0 h0 n) :=
    {h | ∃ j, j ≤ b ∧ h ∈ SZ j}
  have hdisjoint (h) (i j : ℕ) (hij : i ≠ j) (hi : h ∈ S i) (hj : h ∈ S j) : False := by
    apply hij
    have hi_first : (stageHistory B γ a 0 h0 n h.1).firstInsideIndex? = some i := hi.1.1
    have hj_first : (stageHistory B γ a 0 h0 n h.1).firstInsideIndex? = some j := hj.1.1
    exact Option.some.inj (hi_first.symm.trans hj_first)
  have hmem (h) : h ∈ U ↔ ∃ j ≤ b, h ∈ S j := by
    rfl
  have hsumGood : Coupling.probability μ U =
      ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (S j) :=
    probability_eq_sum_of_scale_partition μ S U b hmem hdisjoint
  have hmemZ (h) : h ∈ UZ ↔ ∃ j ≤ b, h ∈ SZ j := by
    rfl
  have hdisjointZ (h) (i j : ℕ) (hij : i ≠ j) (hi : h ∈ SZ i) (hj : h ∈ SZ j) : False := by
    apply hij
    have hi_first : (stageHistory B γ a 0 h0 n h.1).firstInsideIndex? = some i := hi.1.1.1
    have hj_first : (stageHistory B γ a 0 h0 n h.1).firstInsideIndex? = some j := hj.1.1.1
    exact Option.some.inj (hi_first.symm.trans hj_first)
  have hsumSuccess : Coupling.probability μ UZ =
      ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (SZ j) :=
    probability_eq_sum_of_scale_partition μ SZ UZ b hmemZ hdisjointZ
  have hterm (j : ℕ) (hj : j ∈ Finset.range (b + 1)) :
      (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ (S j) ≤
        Coupling.probability μ (SZ j) := by
    have hjb : j ≤ b := by
      have hlt := Finset.mem_range.mp hj
      omega
    have hbase := probability_goodScale_exactZeroAtReturnEnclosing_mul_lower
      Q B γ a ha h0 n j (zeroHeightReturnIndex j)
      (two_mul_zeroHeightReturnIndex j) (by
        simpa only [two_mul_zeroHeightReturnIndex] using hdepth j hjb) hgeom
    have hlen : zeroHeightWalkLength j ≤ b + 2 := by
      have htwo := zeroHeightWalkLength_le_add_two j
      omega
    have hsqrt : Real.sqrt (zeroHeightWalkLength j) ≤ Real.sqrt (b + 2) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast hlen
    have hpos := zeroHeightWalkLength_pos j
    have hfrac : 1 / (2 * Real.sqrt (b + 2)) ≤
        1 / (2 * Real.sqrt (zeroHeightWalkLength j)) := by
      apply one_div_le_one_div_of_le
        (by positivity : (0 : ℝ) < 2 * Real.sqrt (zeroHeightWalkLength j))
      exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    have hnonneg : 0 ≤ Coupling.probability μ (S j) := Coupling.probability_nonneg μ _
    calc
      (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ (S j) =
          Coupling.probability μ (S j) * (1 / (2 * Real.sqrt (b + 2))) := by ring
      _ ≤ Coupling.probability μ (S j) *
          (1 / (2 * Real.sqrt (zeroHeightWalkLength j))) :=
        mul_le_mul_of_nonneg_left hfrac hnonneg
      _ = Coupling.probability μ (S j) /
          (2 * Real.sqrt (zeroHeightWalkLength j)) := by ring
      _ ≤ Coupling.probability μ (SZ j) := hbase
  have hc : (0 : ℝ) ≤ 1 / (2 * Real.sqrt (b + 2)) := by positivity
  have hmono : UZ ⊆ {h |
      BoundedGoodScaleCor43History Q B b (stageHistory B γ a 0 h0 n h.1) ∧
        HasExactZeroFirstInsideEnclosing Q B γ a h0 n h} := by
    rintro h ⟨j, hjb, hg, δ, hindex, hget, hδ, hQ⟩
    refine ⟨⟨j, hjb, hg⟩, ?_⟩
    exact ⟨zeroHeightWalkLength j - 1, δ, hindex, hget, hδ, hQ⟩
  calc
    1 / (4 * Real.sqrt (b + 2)) =
        (1 / 2 : ℝ) * (1 / (2 * Real.sqrt (b + 2))) := by ring
    _ ≤ Coupling.probability μ U * (1 / (2 * Real.sqrt (b + 2))) :=
      mul_le_mul_of_nonneg_right hprotected hc
    _ = (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ U := by ring
    _ = (1 / (2 * Real.sqrt (b + 2))) *
        ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (S j) := by rw [hsumGood]
    _ = ∑ j ∈ Finset.range (b + 1),
        (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ (S j) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (SZ j) :=
      Finset.sum_le_sum hterm
    _ = Coupling.probability μ UZ := hsumSuccess.symm
    _ ≤ Coupling.probability μ {h |
        BoundedGoodScaleCor43History Q B b (stageHistory B γ a 0 h0 n h.1) ∧
          HasExactZeroFirstInsideEnclosing Q B γ a h0 n h} :=
      Coupling.probability_mono hmono

/-- Literal dyadic form of the final `2^S ≥ C₀*r` gate at the corrected
return index. The enclosing exponent is recovered on each actual trace domain;
there is no fictitious default exponent for a missing loop. -/
def ReturnDyadicGate (v : ℤ × ℤ) (C₀ r : ℕ) {B : Finset (ℤ × ℤ)} (j : ℕ)
    (hist : EssentialHistory B) : Prop :=
  ∀ D, hist.domains[zeroHeightWalkLength j - 1]? = some D →
    ∃ q, C₀ * r ≤ 2 ^ q ∧ vertexBox v (2 ^ q) ⊆ D

lemma returnScaleGate_observationBox_of_dyadic {v : ℤ × ℤ} {C₀ r : ℕ}
    (hC : 1 ≤ C₀) {B : Finset (ℤ × ℤ)} {j : ℕ} {hist : EssentialHistory B}
    (hscale : ReturnDyadicGate v C₀ r j hist) :
    ReturnScaleGate (observationBox v r) j hist := by
  intro D hD
  obtain ⟨q, hq, hbox⟩ := hscale D hD
  apply (vertexBox_subset_vertexBox v (show r ≤ 2 ^ q by
    calc
      r = 1 * r := by omega
      _ ≤ C₀ * r := Nat.mul_le_mul_right r hC
      _ ≤ 2 ^ q := hq)).trans hbox

/-- Bounded loop count together with the literal final dyadic gate. -/
def GoodDyadicScaleCor43History (v : ℤ × ℤ) (C₀ r : ℕ) {B : Finset (ℤ × ℤ)}
    (j : ℕ) (hist : EssentialHistory B) : Prop :=
  GoodCor43History B j hist ∧ ReturnDyadicGate v C₀ r j hist

/-- One global history union carrying both the outside-loop bound and the
return-index scale survival condition. -/
def BoundedGoodDyadicScaleCor43History (v : ℤ × ℤ) (C₀ r : ℕ)
    {B : Finset (ℤ × ℤ)} (b : ℕ) (hist : EssentialHistory B) : Prop :=
  ∃ j, j ≤ b ∧ GoodDyadicScaleCor43History v C₀ r j hist

lemma boundedGoodScale_observationBox_of_boundedGoodDyadic {v : ℤ × ℤ} {C₀ r : ℕ}
    (hC : 1 ≤ C₀) {B : Finset (ℤ × ℤ)} {b : ℕ} {hist : EssentialHistory B}
    (h : BoundedGoodDyadicScaleCor43History v C₀ r b hist) :
    BoundedGoodScaleCor43History (observationBox v r) B b hist := by
  obtain ⟨j, hjb, hgood, hscale⟩ := h
  exact ⟨j, hjb, hgood, returnScaleGate_observationBox_of_dyadic hC hscale⟩

/-- Source-domain and observation-box specialization on the fibre of depth
`C*(a+1)+2`. The initial prescale gate places `Q_r` in the test region; the
protected global history supplies the separate *return-index* enclosure gate. -/
theorem probability_sourceDomain_observationBox_firstInsideEnclosing_uniform_lower
    (G : DomainData v K a s) (C r : ℕ)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    (hgate : observationConstant G * r ≤ 2 ^ s)
    (hgeom : StoppedHistoryGeometry G.current a0 ha 0 h0 (returnDepth G C))
    [Fintype (SurvivingExtension G.current a0 0 h0 (returnDepth G C))]
    [Nonempty (SurvivingExtension G.current a0 0 h0 (returnDepth G C))]
    (hprotected : 1 / 2 ≤ Coupling.probability
      (survivingUniformLaw G.current a0 0 h0 (returnDepth G C))
      {h | BoundedGoodDyadicScaleCor43History v (observationConstant G) r
        (loopCountBound G C)
        (stageHistory (testBox G) G.current a0 0 h0 (returnDepth G C) h.1)}) :
    1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      Coupling.probability (survivingUniformLaw G.current a0 0 h0 (returnDepth G C))
        {h | BoundedGoodScaleCor43History (observationBox v r) (testBox G)
            (loopCountBound G C)
            (stageHistory (testBox G) G.current a0 0 h0 (returnDepth G C) h.1) ∧
          HasExactZeroFirstInsideEnclosing (observationBox v r) (testBox G)
            G.current a0 h0 (returnDepth G C) h} := by
  have _htest : observationBox v r ⊆ testBox G := observationBox_subset_testBox G hgate
  have hscaleProtected : 1 / 2 ≤ Coupling.probability
      (survivingUniformLaw G.current a0 0 h0 (returnDepth G C))
      {h | BoundedGoodScaleCor43History (observationBox v r) (testBox G)
        (loopCountBound G C)
        (stageHistory (testBox G) G.current a0 0 h0 (returnDepth G C) h.1)} := by
    apply hprotected.trans
    apply Coupling.probability_mono
    intro h hh
    exact boundedGoodScale_observationBox_of_boundedGoodDyadic
      (show 1 ≤ observationConstant G by
        have htwo := observationConstant_ge_two G
        omega) hh
  have hbase := probability_boundedGoodScale_exactZeroFirstInsideEnclosing_uniform_lower
    (observationBox v r) (testBox G) G.current a0 ha h0
    (returnDepth G C) (loopCountBound G C) (returnDepth_spec G C) hgeom hscaleProtected
  exact hbase

end
end SquareIce.RaySpinka.Cor43SourceGeometry
