import SquareIce.RaySpinka.Exploration.FiniteExploration

/-!
# Adaptive Ray--Spinka loop states and the zero-height return estimate

This module makes the missing loop/failure state explicit and constructs the
outermost member of a finite nested family of certified level loops.  It also
computes the exact return probability of a finite simple random walk and proves
an explicit inverse-square-root lower bound.  These are the deterministic and
combinatorial parts of the two-iteration argument in Ray--Spinka, Section 4.2.

No loop-count tail, essential-loop law, absolute-height comparison, adaptive
filtration, or scale-uniform coupling theorem is asserted here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

/-- A nearest-neighbour step avoiding every vertex of a circuit. -/
def AvoidingColoringStep (γ : List (ℤ × ℤ)) (z w : ℤ × ℤ) : Prop :=
  ColoringAdjacent z w ∧ z ∉ γ ∧ w ∉ γ

/-- A certified level loop records its enclosed domain, an exterior anchor,
and a proof of exact graph separation.  The enclosure is therefore the region
from which the anchor cannot be reached without hitting the circuit; it is not
an arbitrary finite set.  Producing such certificates from polygonal circuits
still requires the separate planar/Jordan input. -/
structure CertifiedLevelLoop (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) (q : ℤ) where
  circuit : List (ℤ × ℤ)
  enclosed : Finset (ℤ × ℤ)
  exterior : ℤ × ℤ
  target_mem : v ∈ enclosed
  circuit_subset : ∀ z ∈ circuit, z ∈ enclosed
  exterior_not_mem : exterior ∉ enclosed
  exterior_not_circuit : exterior ∉ circuit
  separates : ∀ z, z ∈ enclosed ↔ z ∈ circuit ∨
    ¬ Relation.ReflTransGen (AvoidingColoringStep circuit) z exterior
  level : ∀ z ∈ circuit, h z % q = 0
  circuit_ne : circuit ≠ []

lemma certifiedLevelLoop_enclosed_ext {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    (γ δ : CertifiedLevelLoop h v q) (hc : γ.circuit = δ.circuit)
    (he : γ.exterior = δ.exterior) : γ.enclosed = δ.enclosed := by
  ext z
  rw [γ.separates, δ.separates, hc, he]

/-- Pairwise nested enclosed domains are the order needed for outermost-loop
selection. -/
def NestedLoopFamily {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    (C : Finset (CertifiedLevelLoop h v q)) : Prop :=
  ∀ γ ∈ C, ∀ δ ∈ C, γ.enclosed ⊆ δ.enclosed ∨ δ.enclosed ⊆ γ.enclosed

/-- Choose a loop with maximum enclosed cardinality in a nonempty finite
family.  The choice is explicit and its defining properties are proved below. -/
noncomputable def outermostEnclosedLoop {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    (C : Finset (CertifiedLevelLoop h v q)) (hC : C.Nonempty) :
    CertifiedLevelLoop h v q :=
  Classical.choose (C.exists_max_image (fun γ => γ.enclosed.card) hC)

lemma outermostEnclosedLoop_mem {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    (C : Finset (CertifiedLevelLoop h v q)) (hC : C.Nonempty) :
    outermostEnclosedLoop C hC ∈ C :=
  (Classical.choose_spec (C.exists_max_image (fun γ => γ.enclosed.card) hC)).1

lemma outermostEnclosedLoop_card_ge {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    (C : Finset (CertifiedLevelLoop h v q)) (hC : C.Nonempty)
    {δ : CertifiedLevelLoop h v q} (hδ : δ ∈ C) :
    δ.enclosed.card ≤ (outermostEnclosedLoop C hC).enclosed.card :=
  (Classical.choose_spec (C.exists_max_image (fun γ => γ.enclosed.card) hC)).2 δ hδ

/-- The genuine finite outermost/failure sentinel: no discovered loop, or a
maximum-enclosed-domain loop among the discovered candidates. -/
noncomputable def outermostLoop? {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    (C : Finset (CertifiedLevelLoop h v q)) : Option (CertifiedLevelLoop h v q) :=
  if hC : C.Nonempty then some (outermostEnclosedLoop C hC) else none

lemma outermostLoop?_eq_some {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    (C : Finset (CertifiedLevelLoop h v q)) (hC : C.Nonempty) :
    outermostLoop? C = some (outermostEnclosedLoop C hC) := dif_pos hC

lemma outermostLoop?_eq_none {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    (C : Finset (CertifiedLevelLoop h v q)) (hC : ¬ C.Nonempty) :
    outermostLoop? C = none := dif_neg hC

lemma outermost_enclosed_subset {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    {C : Finset (CertifiedLevelLoop h v q)} (hnested : NestedLoopFamily C)
    (hC : C.Nonempty) {δ : CertifiedLevelLoop h v q} (hδ : δ ∈ C) :
    δ.enclosed ⊆ (outermostEnclosedLoop C hC).enclosed := by
  let γ := outermostEnclosedLoop C hC
  rcases hnested γ (outermostEnclosedLoop_mem C hC) δ hδ with hγδ | hδγ
  · have hc := outermostEnclosedLoop_card_ge C hC hδ
    have heq : γ.enclosed = δ.enclosed := Finset.eq_of_subset_of_card_le hγδ hc
    exact heq.ge
  · exact hδγ

/-- The source's `S_i = -1` convention when the primed loop does not exist. -/
noncomputable def loopDyadicExponent {v : ℤ × ℤ} :
    Option (Finset (ℤ × ℤ)) → ℤ
  | none => -1
  | some D => enclosedDyadicExponent D v

@[simp] lemma loopDyadicExponent_none (v : ℤ × ℤ) :
    loopDyadicExponent (v := v) none = -1 := rfl

@[simp] lemma loopDyadicExponent_some (v : ℤ × ℤ) (D : Finset (ℤ × ℤ)) :
    loopDyadicExponent (v := v) (some D) = enclosedDyadicExponent D v := rfl

/-- Nesting of the actual primed domains gives monotonicity before failure. -/
lemma loopDyadicExponent_mono {v : ℤ × ℤ} {D E : Finset (ℤ × ℤ)}
    (hDE : D ⊆ E) :
    loopDyadicExponent (v := v) (some D) ≤ loopDyadicExponent (v := v) (some E) := by
  simp only [loopDyadicExponent_some]
  exact_mod_cast enclosedDyadicExponent_mono hDE v

/-- State of one exploration iteration.  `prime = none` is the actual failure
sentinel, rather than the ambiguous exponent-zero convention. -/
structure AdaptiveLoopState (v : ℤ × ℤ) where
  unprimed : Finset (ℤ × ℤ)
  prime : Option (Finset (ℤ × ℤ))
  prime_subset : ∀ D, prime = some D → D ⊆ unprimed
  succeeded : Bool

/-- The zero-height event is not an unspecified existence flag.  It selects
the previously constructed outermost loop and requires that exact circuit to
have height zero in both samples; the common enclosed domain is installed in
both coordinates of the new state. -/
def CommonZeroHeightLoop {v : ℤ × ℤ} (new : AdaptiveLoopState v)
    (h h' : ℤ × ℤ → ℤ) : Prop :=
  ∃ (C : Finset (CertifiedLevelLoop h v 6)) (hC : C.Nonempty),
    let γ := outermostEnclosedLoop C hC
    outermostLoop? C = some γ ∧
    new.prime = some γ.enclosed ∧ new.unprimed = γ.enclosed ∧
    new.succeeded = true ∧ ∀ z ∈ γ.circuit, h z = 0 ∧ h' z = 0

lemma commonZeroHeightLoop_succeeded {v : ℤ × ℤ}
    {new : AdaptiveLoopState v} {h h' : ℤ × ℤ → ℤ}
    (hs : CommonZeroHeightLoop new h h') : new.succeeded = true := by
  obtain ⟨C, hC, _, _, _, hsuccess, _⟩ := hs
  exact hsuccess

/-- A failed state carries no primed loop and has not succeeded. -/
def LoopFailed {v : ℤ × ℤ} (s : AdaptiveLoopState v) : Prop :=
  s.prime = none ∧ s.succeeded = false

lemma LoopFailed.exponent_eq_neg_one {v : ℤ × ℤ} {s : AdaptiveLoopState v}
    (hf : LoopFailed s) : loopDyadicExponent (v := v) s.prime = -1 := by
  rw [hf.1, loopDyadicExponent_none]


/-- Failure is a concrete next state: the empty primed loop is retained and
no success flag is set. -/
def AdaptiveLoopState.failure {v : ℤ × ℤ} (s : AdaptiveLoopState v) :
    AdaptiveLoopState v where
  unprimed := s.unprimed
  prime := none
  prime_subset := by
    intro D hD
    contradiction
  succeeded := false

lemma AdaptiveLoopState.failure_failed {v : ℤ × ℤ} (s : AdaptiveLoopState v) :
    LoopFailed s.failure := ⟨rfl, rfl⟩

lemma AdaptiveLoopState.failure_exponent {v : ℤ × ℤ} (s : AdaptiveLoopState v) :
    loopDyadicExponent (v := v) s.failure.prime = -1 :=
  s.failure_failed.exponent_eq_neg_one

/-- The abstract two-iteration transition.  Its first step is the literal
bounded-loss package (4.8); its second step uses the constructed common
zero-height loop. -/
structure TwoIterationTransition (v : ℤ × ℤ) (a s : ℕ)
    (h h' : ℤ × ℤ → ℤ) where
  state0 : AdaptiveLoopState v
  state1 : AdaptiveLoopState v
  state2 : AdaptiveLoopState v
  oldPrime : Finset (ℤ × ℤ)
  newPrime : Finset (ℤ × ℤ)
  new : Finset (ℤ × ℤ)
  before_prime : state0.prime = some oldPrime
  middle_prime : state1.prime = some newPrime
  middle_unprimed : state1.unprimed = new
  oldExponent : enclosedDyadicExponent oldPrime v = s
  boundedLoss : BoundedLossGeometry v a s oldPrime newPrime new
  commonZero : CommonZeroHeightLoop state2 h h'

lemma TwoIterationTransition.decrement_le {v : ℤ × ℤ} {a s : ℕ}
    {h h' : ℤ × ℤ → ℤ} (T : TwoIterationTransition v a s h h') :
    dyadicRadiusDecrement T.oldPrime T.new v ≤ a := by
  exact T.boundedLoss.decrement_le T.oldExponent

lemma TwoIterationTransition.succeeded {v : ℤ × ℤ} {a s : ℕ}
    {h h' : ℤ × ℤ → ℤ} (T : TwoIterationTransition v a s h h') :
    T.state2.succeeded = true :=
  commonZeroHeightLoop_succeeded T.commonZero

/-- One fair simple-random-walk increment, with `true = +1`. -/
def walkStep (b : Bool) : ℤ := if b then 1 else -1

/-- Endpoint of a finite path of independent fair increments. -/
def walkEndpoint {n : ℕ} (x : Fin n → Bool) : ℤ := ∑ i, walkStep (x i)

/-- Sites carrying a positive increment. -/
def positiveWalkSites {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i

lemma walkStep_eq (b : Bool) :
    walkStep b = 2 * (if b then (1 : ℤ) else 0) - 1 := by
  cases b <;> simp [walkStep]

lemma walkEndpoint_eq_twice_card_sub {n : ℕ} (x : Fin n → Bool) :
    walkEndpoint x = 2 * (positiveWalkSites x).card - n := by
  simp_rw [walkEndpoint, walkStep_eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [positiveWalkSites, Finset.sum_boole]

lemma walkEndpoint_eq_zero_iff {n : ℕ} (x : Fin n → Bool) :
    walkEndpoint x = 0 ↔ 2 * (positiveWalkSites x).card = n := by
  rw [walkEndpoint_eq_twice_card_sub]
  omega

/-- The exact finite event of return to zero after `2*k` steps. -/
def walkReturnEvent (k : ℕ) : Set (Fin (2 * k) → Bool) :=
  {x | walkEndpoint x = 0}

noncomputable instance walkReturnEventFintype (k : ℕ) : Fintype (walkReturnEvent k) := by
  classical
  exact Subtype.fintype _

/-- Returning paths are exactly the `k`-subsets of positive-increment sites. -/
noncomputable def walkReturnEquiv (k : ℕ) :
    walkReturnEvent k ≃
      ↥(Finset.univ.powersetCard k : Finset (Finset (Fin (2 * k)))) where
  toFun x :=
    ⟨positiveWalkSites x.1, Finset.mem_powersetCard.mpr
      ⟨Finset.filter_subset _ _, by
        have hx : 2 * (positiveWalkSites x.1).card = 2 * k :=
          (walkEndpoint_eq_zero_iff x.1).mp x.2
        omega⟩⟩
  invFun s :=
    ⟨fun i => decide (i ∈ s.1), by
      apply (walkEndpoint_eq_zero_iff _).mpr
      have hc : (positiveWalkSites (fun i => decide (i ∈ s.1))).card = k := by
        simpa [positiveWalkSites] using (Finset.mem_powersetCard.mp s.2).2
      omega⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases hi : x.1 i <;> simp [positiveWalkSites, hi]
  right_inv s := by
    apply Subtype.ext
    ext i
    simp [positiveWalkSites]

lemma card_walkReturnEvent (k : ℕ) :
    Fintype.card (walkReturnEvent k) = Nat.centralBinom k := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  calc
    Fintype.card (walkReturnEvent k) =
        Fintype.card ↥(Finset.univ.powersetCard k : Finset (Finset (Fin (2 * k)))) :=
      Fintype.card_congr (walkReturnEquiv k)
    _ = (Finset.univ.powersetCard k : Finset (Finset (Fin (2 * k)))).card :=
      Fintype.card_coe _
    _ = (2 * k).choose k := by simp [Finset.card_powersetCard]

/-- The uniform law on all `2^k` equally likely paths of length `k`. -/
noncomputable def uniformWalkLaw (n : ℕ) : PMF (Fin n → Bool) :=
  PMF.uniformOfFintype _

lemma uniformWalkLaw_return (k : ℕ) :
    (uniformWalkLaw (2 * k)).toOuterMeasure (walkReturnEvent k) =
      (Nat.centralBinom k : ℝ≥0∞) / (4 ^ k : ℕ) := by
  rw [uniformWalkLaw, PMF.toOuterMeasure_uniformOfFintype_apply,
    card_walkReturnEvent, Fintype.card_fun, Fintype.card_fin]
  norm_num [Fintype.card_bool, show 2 ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]

/-- Real-valued return probability, without any measure-theoretic limits. -/
noncomputable def walkReturnProbability (k : ℕ) : ℝ :=
  ((uniformWalkLaw (2 * k)).toOuterMeasure (walkReturnEvent k)).toReal

lemma walkReturnProbability_eq (k : ℕ) :
    walkReturnProbability k = (Nat.centralBinom k : ℝ) / (4 ^ k : ℕ) := by
  rw [walkReturnProbability, uniformWalkLaw_return, ENNReal.toReal_div]
  simp


lemma centralBinom_cast_succ (k : ℕ) :
    (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * k + 1) * (Nat.centralBinom k : ℝ) / (k + 1) := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hk).2
  have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * k + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  linear_combination h

/-- A squared form of the sharp-order central-binomial lower bound. -/
lemma centralBinom_sq_lower (k : ℕ) (hk : 1 ≤ k) :
    (16 : ℝ) ^ k ≤ 4 * k * (Nat.centralBinom k : ℝ) ^ 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst k
        norm_num [Nat.centralBinom, Nat.choose]
      · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hi := ih hkpos
        have hkR : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
        have hk1R : (0 : ℝ) < k + 1 := by positivity
        push_cast
        rw [centralBinom_cast_succ, pow_succ]
        calc
          (16 : ℝ) ^ k * 16 ≤ (4 * k * (Nat.centralBinom k : ℝ) ^ 2) * 16 :=
            mul_le_mul_of_nonneg_right hi (by norm_num)
          _ = 64 * k * (Nat.centralBinom k : ℝ) ^ 2 := by ring
          _ ≤ (16 * (2 * k + 1) ^ 2 / (k + 1)) *
                (Nat.centralBinom k : ℝ) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            apply (le_div_iff₀ hk1R).2
            nlinarith
          _ = 4 * (k + 1) *
                (2 * (2 * k + 1) * (Nat.centralBinom k : ℝ) / (k + 1)) ^ 2 := by
            field_simp
            ring

/-- Explicit inverse-square-root return lower bound used in the zero-height
loop calculation.  The constant is one-half and no existential `c` occurs. -/
theorem walkReturnProbability_ge_inv_two_sqrt (k : ℕ) (hk : 1 ≤ k) :
    1 / (2 * Real.sqrt k) ≤ walkReturnProbability k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hsqrt : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hden : (0 : ℝ) < 4 ^ k := by positivity
  rw [walkReturnProbability_eq]
  push_cast
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt k) hden).2
  have hsquared := centralBinom_sq_lower k hk
  have hsquare :
      (4 ^ k : ℝ) ^ 2 ≤ (2 * Real.sqrt k * (Nat.centralBinom k : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hkR.le]
    calc
      (4 ^ k : ℝ) ^ 2 = (16 : ℝ) ^ k := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      _ ≤ 4 * k * (Nat.centralBinom k : ℝ) ^ 2 := hsquared
      _ = 2 ^ 2 * k * (Nat.centralBinom k : ℝ) ^ 2 := by norm_num
  have hmain : (4 ^ k : ℝ) ≤ 2 * Real.sqrt k * (Nat.centralBinom k : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    exact hsquare
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmain

/-- If the number of available loop transitions is bounded by `B`, the same
explicit return lower bound holds with `B` in the denominator. -/
theorem walkReturnProbability_ge_inv_two_sqrt_of_le {k B : ℕ}
    (hk : 1 ≤ k) (hKB : k ≤ B) :
    1 / (2 * Real.sqrt B) ≤ walkReturnProbability k := by
  have hbase := walkReturnProbability_ge_inv_two_sqrt k hk
  apply le_trans ?_ hbase
  have hkR : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hsqrt : Real.sqrt (k : ℝ) ≤ Real.sqrt (B : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hKB
  apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * Real.sqrt k)
  exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)

/-- The parity correction `N'' = N' + 1 + 1_{N' even}` appearing in the
first-zero-height-loop calculation. -/
def zeroHeightWalkLength (N' : ℕ) : ℕ := N' + 1 + if Even N' then 1 else 0

lemma even_zeroHeightWalkLength (N' : ℕ) : Even (zeroHeightWalkLength N') := by
  by_cases hN : Even N'
  · rw [zeroHeightWalkLength, if_pos hN]
    exact hN.add_one.add_one
  · have ho : Odd N' := Nat.not_even_iff_odd.mp hN
    rw [zeroHeightWalkLength, if_neg hN]
    exact ho.add_one

lemma zeroHeightWalkLength_pos (N' : ℕ) : 0 < zeroHeightWalkLength N' := by
  by_cases hN : Even N' <;> simp [zeroHeightWalkLength, hN]

/-- The even number of fair steps whose return endpoint is used. -/
def zeroHeightReturnIndex (N' : ℕ) : ℕ := zeroHeightWalkLength N' / 2

lemma two_mul_zeroHeightReturnIndex (N' : ℕ) :
    2 * zeroHeightReturnIndex N' = zeroHeightWalkLength N' := by
  exact Nat.two_mul_div_two_of_even (even_zeroHeightWalkLength N')

lemma zeroHeightReturnIndex_pos (N' : ℕ) : 0 < zeroHeightReturnIndex N' := by
  have he := two_mul_zeroHeightReturnIndex N'
  have hp := zeroHeightWalkLength_pos N'
  omega

/-- The return mass at the literal parity-corrected walk length. -/
lemma zeroHeightUniformWalkLaw_return (N' : ℕ) :
    (uniformWalkLaw (zeroHeightWalkLength N')).toOuterMeasure
        {x | walkEndpoint x = 0} =
      (Nat.centralBinom (zeroHeightReturnIndex N') : ℝ≥0∞) /
        (4 ^ zeroHeightReturnIndex N' : ℕ) := by
  rw [← two_mul_zeroHeightReturnIndex N']
  exact uniformWalkLaw_return (zeroHeightReturnIndex N')

/-- The precise small-domain random-walk input after the parity correction. -/
theorem zeroHeightReturnProbability_lower (N' : ℕ) :
    1 / (2 * Real.sqrt (zeroHeightWalkLength N')) ≤
      walkReturnProbability (zeroHeightReturnIndex N') := by
  apply walkReturnProbability_ge_inv_two_sqrt_of_le
    (zeroHeightReturnIndex_pos N')
  have he := two_mul_zeroHeightReturnIndex N'
  omega

end
end SquareIce.RaySpinka
