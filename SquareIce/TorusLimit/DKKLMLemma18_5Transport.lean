import SquareIce.TorusLimit.DKKLMConditionalTower
import SquareIce.TorusLimit.DKKLMOddSpinCompletionCount

/-!
# Measure transport for the reveal-conditioned torus FKG theorem

This file proves only finite-measure transport.  In particular, it does not
assert that the raw E8 projection has been constructed, and it does not add
an association hypothesis.  The final corollary consumes an actual weight
identity (or, more generally, normalized-moment identities) and applies the
canonical conditional tower.
-/

open scoped BigOperators

namespace SquareIce.TorusLimit.DKKLMAuxiliary.Lemma18_5Transport

open SquareIce.TorusLimit
open SquareIce Environment.Torus

noncomputable section

/-- Unnormalized expectation on an arbitrary finite carrier. -/
def finiteMoment {α : Type*} [Fintype α] (w : α → ℝ) (F : α → ℝ) : ℝ :=
  ∑ x, w x * F x

/-- Total finite weight. -/
def finiteMass {α : Type*} [Fintype α] (w : α → ℝ) : ℝ :=
  ∑ x, w x

/-- Nonnegative weights have nonnegative finite mass. -/
lemma finiteMass_nonneg {α : Type*} [Fintype α] {w : α → ℝ} (hw : 0 ≤ w) :
    0 ≤ finiteMass w := by
  unfold finiteMass
  exact Finset.sum_nonneg fun x _ => hw x

/-- Normalized finite expectation. -/
def finiteNormalizedMoment {α : Type*} [Fintype α] (w : α → ℝ) (F : α → ℝ) : ℝ :=
  finiteMoment w F / finiteMass w

/-- The raw weight pushed forward along a finite coordinate projection. -/
noncomputable def pushforwardWeight {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β) (w : α → ℝ) : β → ℝ := by
  classical
  exact fun y => ∑ x, if p x = y then w x else 0

lemma pushforwardWeight_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β) {w : α → ℝ} (hw : 0 ≤ w) : 0 ≤ pushforwardWeight p w := by
  classical
  intro y
  unfold pushforwardWeight
  exact Finset.sum_nonneg fun x _ => by split <;> first | exact hw x | exact le_rfl

/-- Pushing forward a weight computes moments of the pulled-back observable. -/
theorem finiteMoment_pushforwardWeight {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β) (w : α → ℝ) (F : β → ℝ) :
    finiteMoment (pushforwardWeight p w) F = finiteMoment w (fun x => F (p x)) := by
  classical
  unfold finiteMoment pushforwardWeight
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- In particular, pushforward preserves total mass. -/
theorem finiteMass_pushforwardWeight {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β) (w : α → ℝ) :
    finiteMass (pushforwardWeight p w) = finiteMass w := by
  classical
  have h := finiteMoment_pushforwardWeight p w (fun _ => 1)
  simpa only [finiteMoment, mul_one, finiteMass] using h

/-- Normalized moments are invariant under finite pushforward. -/
theorem finiteNormalizedMoment_pushforwardWeight {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β) (w : α → ℝ) (F : β → ℝ) :
    finiteNormalizedMoment (pushforwardWeight p w) F =
      finiteNormalizedMoment w (fun x => F (p x)) := by
  unfold finiteNormalizedMoment
  rw [finiteMoment_pushforwardWeight, finiteMass_pushforwardWeight]

/-- Positive (indeed, nonzero) scalar multiples have the same normalized
finite expectations. -/
theorem finiteNormalizedMoment_smul {α : Type*} [Fintype α]
    (k : ℝ) (hk : k ≠ 0) (w : α → ℝ) (F : α → ℝ) :
    finiteNormalizedMoment (fun x => k * w x) F = finiteNormalizedMoment w F := by
  unfold finiteNormalizedMoment finiteMoment finiteMass
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hk]

/-- Pushforward along an odd-spin-style collapse preserves every normalized
moment that is invariant under the collapse, including after multiplication
by a nonzero global scalar. -/
theorem finiteNormalizedMoment_pushforwardWeight_smul_of_comp_eq
    {α : Type*} [Fintype α] (p : α → α) (k : ℝ) (hk : k ≠ 0)
    (w : α → ℝ) (F : α → ℝ) (hF : ∀ x, F (p x) = F x) :
    finiteNormalizedMoment (pushforwardWeight p (fun x => k * w x)) F =
      finiteNormalizedMoment w F := by
  rw [finiteNormalizedMoment_pushforwardWeight]
  have hcomp : (fun x => F (p x)) = F := funext hF
  rw [hcomp]
  exact finiteNormalizedMoment_smul k hk w F

/-- Retain only the fixed points of a collapse.  This is the raw representative
weight obtained after summing odd-spin completions. -/
noncomputable def collapseSectionWeight {α : Type*} [Fintype α]
    (p : α → α) (w : α → ℝ) : α → ℝ := by
  classical
  exact fun x => if p x = x then w x else 0

/-- A constant-cardinality collapse of a fibre-invariant weight has exactly
`n` times the retained representative weight. -/
theorem pushforwardWeight_eq_card_mul_collapseSectionWeight
    {α : Type*} [Fintype α] (p : α → α) (w : α → ℝ) (n : ℕ)
    (hp : ∀ x, p (p x) = p x) (hw : ∀ x, w (p x) = w x)
    (hcard : ∀ x, Nat.card {y // p y = p x} = n) :
    pushforwardWeight p w = fun x => (n : ℝ) * collapseSectionWeight p w x := by
  classical
  funext z
  by_cases hz : p z = z
  · unfold pushforwardWeight collapseSectionWeight
    rw [if_pos hz]
    have hterm (y : α) : (if p y = z then w y else 0) =
        (if p y = z then w z else 0) := by
      split_ifs with hy
      · rw [← hw y, hy]
      · rfl
    calc
      (∑ y, if p y = z then w y else 0) =
          ∑ y, if p y = z then w z else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        exact hterm y
      _ = (n : ℝ) * w z := by
        have hc : (Finset.univ.filter fun y => p y = z).card = n := by
          rw [← Fintype.card_subtype]
          have h := hcard z
          rw [Nat.card_eq_fintype_card] at h
          simpa only [hz] using h
        simp [Finset.sum_ite, hc, nsmul_eq_mul]
  · unfold pushforwardWeight collapseSectionWeight
    rw [if_neg hz, mul_zero]
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with hy
    · exfalso
      apply hz
      calc
        p z = p (p y) := by rw [hy]
        _ = p y := hp y
        _ = z := hy
    · rfl

/-- If every collapse fibre has the same aggregate multiplicity `n`, recorded
by the displayed pushforward/section identity, normalized representative
moments equal normalized moments on the full carrier. -/
theorem finiteNormalizedMoment_collapseSectionWeight_of_pushforward_eq_smul
    {α : Type*} [Fintype α] (p : α → α) (w : α → ℝ)
    (n : ℝ) (hn : n ≠ 0) (F : α → ℝ) (hF : ∀ x, F (p x) = F x)
    (hrel : pushforwardWeight p w = fun x => n * collapseSectionWeight p w x) :
    finiteNormalizedMoment (collapseSectionWeight p w) F = finiteNormalizedMoment w F := by
  have h := finiteNormalizedMoment_pushforwardWeight p w F
  have hcomp : (fun x => F (p x)) = F := funext hF
  rw [hcomp, hrel, finiteNormalizedMoment_smul n hn] at h
  exact h

/-- Transport a covariance inequality across three exact normalized-moment
identities.  This is measure transport, not an association premise. -/
theorem covariance_le_of_normalizedMoment_eq {α : Type*} [Fintype α]
    {w v : α → ℝ} (F G : α → ℝ)
    (hF : finiteNormalizedMoment w F = finiteNormalizedMoment v F)
    (hG : finiteNormalizedMoment w G = finiteNormalizedMoment v G)
    (hFG : finiteNormalizedMoment w (fun z => F z * G z) =
      finiteNormalizedMoment v (fun z => F z * G z))
    (h : finiteNormalizedMoment v F * finiteNormalizedMoment v G ≤
      finiteNormalizedMoment v (fun z => F z * G z)) :
    finiteNormalizedMoment w F * finiteNormalizedMoment w G ≤
      finiteNormalizedMoment w (fun z => F z * G z) := by
  rw [hF, hG, hFG]
  exact h

/-- The canonical normalized moment is the same finite expectation, written
on the product carrier. -/
lemma finiteNormalizedMoment_torusSignedJointWeight {L : ℕ} [NeZero L]
    (hL : Even L) (c : ℝ) (R Q Qplus Qminus : Finset (Vertex L))
    (ξ : Vertex L → Bool) (F : TorusSignedState L → ℝ) :
    finiteNormalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) F =
      normalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) F := by
  unfold finiteNormalizedMoment finiteMoment finiteMass normalizedMoment totalMoment
  rw [totalMass_eq_sum_weight]

/-- Canonical-tower covariance in the finite-expectation notation. -/
theorem torusSignedJointWeight_finiteNormalizedMoment_mul_le {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (F G : TorusSignedState L → ℝ) (hF : Monotone F) (hG : Monotone G) :
    finiteNormalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) F *
        finiteNormalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) G ≤
      finiteNormalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
        (fun z => F z * G z) := by
  simp_rw [finiteNormalizedMoment_torusSignedJointWeight]
  exact torusSignedJointWeight_normalizedMoment_mul_le hL hc R Q Qplus Qminus ξ F G hF hG

/-- Transport the canonical conditional tower across exact normalized-moment
identities supplied by a projected-law theorem.  No desired covariance or
association statement occurs among the hypotheses. -/
theorem finiteNormalizedMoment_mul_le_of_eq_torusSignedJointWeight {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (w : TorusSignedState L → ℝ) (F G : TorusSignedState L → ℝ)
    (hF : Monotone F) (hG : Monotone G)
    (hmoment : ∀ H : TorusSignedState L → ℝ,
      finiteNormalizedMoment w H =
        finiteNormalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) H) :
    finiteNormalizedMoment w F * finiteNormalizedMoment w G ≤
      finiteNormalizedMoment w (fun z => F z * G z) := by
  rw [hmoment F, hmoment G, hmoment (fun z => F z * G z)]
  exact torusSignedJointWeight_finiteNormalizedMoment_mul_le hL hc R Q Qplus Qminus ξ F G hF hG

/-- Real-valued atom weights of a finite probability mass function. -/
noncomputable def pmfRealWeight {α : Type*} [Fintype α] (p : PMF α) : α → ℝ :=
  fun x => (p x).toReal

/-- Ordinary real expectation on a finite PMF. -/
noncomputable def pmfExpectation {α : Type*} [Fintype α] (p : PMF α) (F : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * F x

/-- The explicit normalized PMF of a nonnegative, positive-mass finite
weight. -/
noncomputable def normalizedWeightPMF {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : 0 ≤ w) (hmass : 0 < finiteMass w) : PMF α := by
  classical
  have hnonneg (x : α) : 0 ≤ w x / finiteMass w :=
    div_nonneg (hw x) (finiteMass_nonneg hw)
  have hsum : ∑ x, w x / finiteMass w = 1 := by
    rw [← Finset.sum_div]
    change finiteMass w / finiteMass w = 1
    exact div_self hmass.ne'
  refine PMF.ofFintype (fun x => ENNReal.ofReal (w x / finiteMass w)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hnonneg x), hsum,
    ENNReal.ofReal_one]

@[simp] theorem normalizedWeightPMF_apply {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : 0 ≤ w) (hmass : 0 < finiteMass w) (x : α) :
    normalizedWeightPMF w hw hmass x = ENNReal.ofReal (w x / finiteMass w) := rfl

/-- Real atom weights of the normalized PMF are the normalized raw weights. -/
theorem pmfRealWeight_normalizedWeightPMF {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : 0 ≤ w) (hmass : 0 < finiteMass w) :
    pmfRealWeight (normalizedWeightPMF w hw hmass) = fun x => w x / finiteMass w := by
  funext x
  unfold pmfRealWeight
  rw [normalizedWeightPMF_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (hw x) (finiteMass_nonneg hw))

/-- Expectation under the explicit normalized PMF is exactly normalized
finite summation against the raw weight. -/
theorem pmfExpectation_normalizedWeightPMF {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : 0 ≤ w) (hmass : 0 < finiteMass w) (F : α → ℝ) :
    pmfExpectation (normalizedWeightPMF w hw hmass) F = finiteNormalizedMoment w F := by
  unfold pmfExpectation finiteNormalizedMoment finiteMoment
  simp_rw [normalizedWeightPMF_apply,
    ENNReal.toReal_ofReal (div_nonneg (hw _) (finiteMass_nonneg hw)),
    div_mul_eq_mul_div, ← Finset.sum_div]

/-- Finite PMF atom weights have total mass one. -/
theorem finiteMass_pmfRealWeight {α : Type*} [Fintype α] (p : PMF α) :
    finiteMass (pmfRealWeight p) = 1 := by
  classical
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), ENNReal.toReal_one] at h'
  exact h'

/-- Normalized moments of the real atom weights are exactly PMF
expectations. -/
theorem finiteNormalizedMoment_pmfRealWeight {α : Type*} [Fintype α]
    (p : PMF α) (F : α → ℝ) :
    finiteNormalizedMoment (pmfRealWeight p) F = pmfExpectation p F := by
  unfold finiteNormalizedMoment pmfExpectation finiteMoment
  rw [finiteMass_pmfRealWeight, div_one]
  rfl

/-- The real atom weight of a finite PMF pushforward is the pushforward of
its real atom weight. -/
theorem pmfRealWeight_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) :
    pmfRealWeight (p.map f) = pushforwardWeight f (pmfRealWeight p) := by
  classical
  funext y
  unfold pmfRealWeight pushforwardWeight
  rw [PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun a _ => by
    split
    · exact p.apply_ne_top a
    · exact ENNReal.zero_ne_top)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = y
  · subst y
    simp
  · simp [h, Ne.symm h]

/-- Finite PMF expectation is natural under `PMF.map`. -/
theorem pmfExpectation_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (F : β → ℝ) :
    pmfExpectation (p.map f) F = pmfExpectation p (fun x => F (f x)) := by
  change finiteMoment (pmfRealWeight (p.map f)) F =
    finiteMoment (pmfRealWeight p) (fun x => F (f x))
  rw [pmfRealWeight_map]
  exact finiteMoment_pushforwardWeight f (pmfRealWeight p) F

/-- The ○-order on a signed state.  Only even-face spins enter the first
coordinate.  The second coordinate is inclusion of positive open edges; the
third uses `OrderDual`, hence is inclusion of closed negative edges. -/
def EvenSignedLE {L : ℕ} (z z' : TorusSignedState L) : Prop :=
  (∀ x : Vertex L, EvenFace (vertexRep L x) → z.1 x ≤ z'.1 x) ∧ z.2 ≤ z'.2

/-- An observable is ○-increasing when it respects `EvenSignedLE`.  This also
rules out dependence on the irrelevant odd-spin representative. -/
def EvenSignedMonotone {L : ℕ} (F : TorusSignedState L → ℝ) : Prop :=
  ∀ {z z' : TorusSignedState L}, EvenSignedLE z z' → F z ≤ F z'

/-- ○-monotonicity implies monotonicity for the stronger product order used
by the canonical finite tower. -/
theorem monotone_of_evenSignedMonotone {L : ℕ} {F : TorusSignedState L → ℝ}
    (hF : EvenSignedMonotone F) : Monotone F := by
  intro z z' hzz'
  apply hF
  refine ⟨?_, hzz'.2⟩
  intro x _hx
  exact hzz'.1 x

/-- Independence of the irrelevant odd-spin representative, with signed
edges held fixed. -/
def OddSpinInvariant {L : ℕ} (F : TorusSignedState L → ℝ) : Prop :=
  ∀ {σ τ : Vertex L → Bool} (bp : Vertex L → Bool)
    (bm : OrderDual (Vertex L → Bool)), SameEvenSpins σ τ →
      F (σ, bp, bm) = F (τ, bp, bm)

/-- Every ○-increasing observable is invariant under changing only odd
spins: the two states are comparable in both directions in `EvenSignedLE`. -/
theorem oddSpinInvariant_of_evenSignedMonotone {L : ℕ} {F : TorusSignedState L → ℝ}
    (hF : EvenSignedMonotone F) : OddSpinInvariant F := by
  intro σ τ bp bm hστ
  apply le_antisymm
  · apply hF
    refine ⟨?_, le_rfl⟩
    intro x hx
    change σ x ≤ τ x
    rw [hστ x hx]
  · apply hF
    refine ⟨?_, le_rfl⟩
    intro x hx
    change τ x ≤ σ x
    rw [hστ x hx]

/-- Odd-spin invariance is inherited by the product observable appearing in
the covariance inequality. -/
theorem OddSpinInvariant.mul {L : ℕ} {F G : TorusSignedState L → ℝ}
    (hF : OddSpinInvariant F) (hG : OddSpinInvariant G) :
    OddSpinInvariant (fun z => F z * G z) := by
  intro σ τ bp bm hστ
  change F (σ, bp, bm) * G (σ, bp, bm) = F (τ, bp, bm) * G (τ, bp, bm)
  rw [hF bp bm hστ, hG bp bm hστ]

/-- Signed couplings depend only on spins at even faces. -/
lemma torusSignedCoupling_eq_of_sameEvenSpins {L : ℕ} [NeZero L]
    (hL : Even L) (s : Bool) (Q Qs : Finset (Vertex L)) (r : ℝ)
    {σ τ : Vertex L → Bool} (hστ : SameEvenSpins σ τ) :
    torusSignedCoupling s Q Qs r σ = torusSignedCoupling s Q Qs r τ := by
  funext x
  have h₁ := OddSpinCompletion.SameEvenSpins_evenDiagonal_fst hL hστ x
  have h₂ := OddSpinCompletion.SameEvenSpins_evenDiagonal_snd hL hστ x
  simp only [torusSignedCoupling]
  rw [h₁, h₂]

/-- On an even-faced reveal support, the canonical signed weight is unchanged
by an arbitrary modification of odd spins. -/
lemma torusSignedJointWeight_eq_of_sameEvenSpins {L : ℕ} [NeZero L]
    (hL : Even L) (c : ℝ) (R Q Qplus Qminus : Finset (Vertex L))
    (hR : ∀ x ∈ R, EvenFace (vertexRep L x)) (ξ : Vertex L → Bool)
    {σ τ : Vertex L → Bool} (hστ : SameEvenSpins σ τ)
    (bp : Vertex L → Bool) (bm : OrderDual (Vertex L → Bool)) :
    torusSignedJointWeight hL c R Q Qplus Qminus ξ (σ, bp, bm) =
      torusSignedJointWeight hL c R Q Qplus Qminus ξ (τ, bp, bm) := by
  classical
  have hc := torusSignedCoupling_eq_of_sameEvenSpins hL true Q Qplus c⁻¹ hστ
  have hm := torusSignedCoupling_eq_of_sameEvenSpins hL false Q Qminus c⁻¹ hστ
  have hA := (spinEvenAgreements_eq_of_sameEvenSpins hL hστ).symm
  have hpW : torusPlusDualIsingWeight hL c Q Qplus σ =
      torusPlusDualIsingWeight hL c Q Qplus τ := by
    unfold torusPlusDualIsingWeight
    rw [hc]
  have hmW : torusMinusDualIsingWeight hL c Q Qminus σ =
      torusMinusDualIsingWeight hL c Q Qminus τ := by
    unfold torusMinusDualIsingWeight
    rw [hm]
  by_cases hσR : ∀ x ∈ R, σ x = ξ x
  · have hτR : ∀ x ∈ R, τ x = ξ x := by
      intro x hx
      rw [← hστ x (hR x hx)]
      exact hσR x hx
    simp only [torusSignedJointWeight, if_pos hσR, if_pos hτR, hA, hpW, hmW]
  · have hτR : ¬∀ x ∈ R, τ x = ξ x := by
      intro h
      apply hσR
      intro x hx
      rw [hστ x (hR x hx)]
      exact h x hx
    simp only [torusSignedJointWeight, if_neg hσR, if_neg hτR]

/-- A collapse which forgets the irrelevant odd-spin representative and
leaves both signed edge fields unchanged. -/
def EvenSpinCollapse {L : ℕ} (p : TorusSignedState L → TorusSignedState L) : Prop :=
  ∀ z, SameEvenSpins (p z).1 z.1 ∧ (p z).2 = z.2

/-- ○-increasing observables are invariant under every even-spin collapse. -/
theorem comp_eq_of_evenSpinCollapse {L : ℕ} {p : TorusSignedState L → TorusSignedState L}
    (hp : EvenSpinCollapse p) {F : TorusSignedState L → ℝ}
    (hF : EvenSignedMonotone F) (z : TorusSignedState L) : F (p z) = F z := by
  have hi : OddSpinInvariant F := oddSpinInvariant_of_evenSignedMonotone hF
  rcases z with ⟨σ, bp, bm⟩
  rcases hpz : p (σ, bp, bm) with ⟨τ, bp', bm'⟩
  have hs := (hp (σ, bp, bm)).1
  rw [hpz] at hs
  have he := (hp (σ, bp, bm)).2
  rw [hpz] at he
  have hb := Prod.mk.inj he
  rcases hb with ⟨rfl, rfl⟩
  exact hi _ _ hs

/-- Canonical weights are invariant under an even-spin collapse on every
even-faced reveal support. -/
lemma torusSignedJointWeight_comp_eq_of_evenSpinCollapse {L : ℕ} [NeZero L]
    (hL : Even L) (c : ℝ) (R Q Qplus Qminus : Finset (Vertex L))
    (hR : ∀ x ∈ R, EvenFace (vertexRep L x)) (ξ : Vertex L → Bool)
    {p : TorusSignedState L → TorusSignedState L} (hp : EvenSpinCollapse p)
    (z : TorusSignedState L) :
    torusSignedJointWeight hL c R Q Qplus Qminus ξ (p z) =
      torusSignedJointWeight hL c R Q Qplus Qminus ξ z := by
  rcases z with ⟨σ, bp, bm⟩
  rcases hpz : p (σ, bp, bm) with ⟨τ, bp', bm'⟩
  have hs := (hp (σ, bp, bm)).1
  rw [hpz] at hs
  have he := (hp (σ, bp, bm)).2
  rw [hpz] at he
  rcases Prod.mk.inj he with ⟨rfl, rfl⟩
  exact torusSignedJointWeight_eq_of_sameEvenSpins hL c R Q Qplus Qminus hR ξ hs _ _

/-- Lemma 18.5 covariance for the actual raw form obtained by summing odd
spin completions and applying a nonzero global normalization scalar.  The
only analytic input is the already canonical signed joint weight; the raw
projection itself supplies the odd-collapse equality. -/
theorem finiteNormalizedMoment_mul_le_pushforwardWeight_smul_torusSignedJointWeight
    {L : ℕ} [NeZero L] (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (p : TorusSignedState L → TorusSignedState L) (hp : EvenSpinCollapse p)
    (k : ℝ) (hk : k ≠ 0) (F G : TorusSignedState L → ℝ)
    (hF : EvenSignedMonotone F) (hG : EvenSignedMonotone G) :
    let w := pushforwardWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z)
    finiteNormalizedMoment w F * finiteNormalizedMoment w G ≤
      finiteNormalizedMoment w (fun z => F z * G z) := by
  dsimp only
  let W := torusSignedJointWeight hL c R Q Qplus Qminus ξ
  have hFi : ∀ z, F (p z) = F z := comp_eq_of_evenSpinCollapse hp hF
  have hGi : ∀ z, G (p z) = G z := comp_eq_of_evenSpinCollapse hp hG
  have hFGi : ∀ z, (fun z => F z * G z) (p z) = (fun z => F z * G z) z := by
    intro z
    dsimp only
    rw [hFi z, hGi z]
  rw [finiteNormalizedMoment_pushforwardWeight_smul_of_comp_eq p k hk W F hFi,
    finiteNormalizedMoment_pushforwardWeight_smul_of_comp_eq p k hk W G hGi,
    finiteNormalizedMoment_pushforwardWeight_smul_of_comp_eq p k hk W _ hFGi]
  exact torusSignedJointWeight_finiteNormalizedMoment_mul_le hL hc R Q Qplus Qminus ξ F G
    (monotone_of_evenSignedMonotone hF) (monotone_of_evenSignedMonotone hG)

/-- Representative-raw-weight form of Lemma 18.5.  The relation `hrel`
records, rather than suppresses, the uniform odd-fibre multiplicity caused by
collapsing the full canonical carrier. -/
theorem finiteNormalizedMoment_mul_le_collapseSectionWeight_smul_torusSignedJointWeight
    {L : ℕ} [NeZero L] (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (p : TorusSignedState L → TorusSignedState L) (hp : EvenSpinCollapse p)
    (k : ℝ) (hk : k ≠ 0) (n : ℝ) (hn : n ≠ 0) (F G : TorusSignedState L → ℝ)
    (hF : EvenSignedMonotone F) (hG : EvenSignedMonotone G)
    (hrel : pushforwardWeight p
        (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z) =
      fun z => n * collapseSectionWeight p
        (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z) z) :
    let w := collapseSectionWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z)
    finiteNormalizedMoment w F * finiteNormalizedMoment w G ≤
      finiteNormalizedMoment w (fun z => F z * G z) := by
  dsimp only
  let W := torusSignedJointWeight hL c R Q Qplus Qminus ξ
  have hFi : ∀ z, F (p z) = F z := comp_eq_of_evenSpinCollapse hp hF
  have hGi : ∀ z, G (p z) = G z := comp_eq_of_evenSpinCollapse hp hG
  have hFGi : ∀ z, (fun z => F z * G z) (p z) = (fun z => F z * G z) z := by
    intro z
    dsimp only
    rw [hFi z, hGi z]
  rw [finiteNormalizedMoment_collapseSectionWeight_of_pushforward_eq_smul
      p (fun z => k * W z) n hn F hFi hrel,
    finiteNormalizedMoment_collapseSectionWeight_of_pushforward_eq_smul
      p (fun z => k * W z) n hn G hGi hrel,
    finiteNormalizedMoment_collapseSectionWeight_of_pushforward_eq_smul
      p (fun z => k * W z) n hn _ hFGi hrel]
  rw [finiteNormalizedMoment_smul k hk, finiteNormalizedMoment_smul k hk,
    finiteNormalizedMoment_smul k hk]
  exact torusSignedJointWeight_finiteNormalizedMoment_mul_le hL hc R Q Qplus Qminus ξ F G
    (monotone_of_evenSignedMonotone hF) (monotone_of_evenSignedMonotone hG)

/-- Lemma 18.5 covariance for representative raw weights, with uniform
collapse multiplicity computed from literal fibre cardinalities. -/
theorem finiteNormalizedMoment_mul_le_collapseSectionWeight_smul_torusSignedJointWeight_of_card
    {L : ℕ} [NeZero L] (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L))
    (hR : ∀ x ∈ R, EvenFace (vertexRep L x)) (ξ : Vertex L → Bool)
    (p : TorusSignedState L → TorusSignedState L) (hp : EvenSpinCollapse p)
    (hp_idem : ∀ z, p (p z) = p z) (k : ℝ) (hk : k ≠ 0)
    (n : ℕ) (hn : n ≠ 0)
    (hcard : ∀ z, Nat.card {x // p x = p z} = n)
    (F G : TorusSignedState L → ℝ)
    (hF : EvenSignedMonotone F) (hG : EvenSignedMonotone G) :
    let w := collapseSectionWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z)
    finiteNormalizedMoment w F * finiteNormalizedMoment w G ≤
      finiteNormalizedMoment w (fun z => F z * G z) := by
  let W := torusSignedJointWeight hL c R Q Qplus Qminus ξ
  have hW : ∀ z, W (p z) = W z :=
    torusSignedJointWeight_comp_eq_of_evenSpinCollapse hL c R Q Qplus Qminus hR ξ hp
  have hw : ∀ z, (fun z => k * W z) (p z) = (fun z => k * W z) z := by
    intro z
    dsimp only
    rw [hW z]
  have hrel := pushforwardWeight_eq_card_mul_collapseSectionWeight p (fun z => k * W z) n
    hp_idem hw hcard
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  exact finiteNormalizedMoment_mul_le_collapseSectionWeight_smul_torusSignedJointWeight
    hL hc R Q Qplus Qminus ξ p hp k hk n hnR F G hF hG hrel

/-- Probability-level form of the canonical-tower transport.  The hypothesis
is an exact identification of all normalized moments with the canonical
weight; the conclusion is the actual PMF covariance inequality. -/
theorem pmfExpectation_mul_le_of_normalizedMoment_eq_torusSignedJointWeight
    {L : ℕ} [NeZero L] (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (p : PMF (TorusSignedState L)) (F G : TorusSignedState L → ℝ)
    (hF : Monotone F) (hG : Monotone G)
    (hmoment : ∀ H : TorusSignedState L → ℝ,
      pmfExpectation p H =
        finiteNormalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) H) :
    pmfExpectation p F * pmfExpectation p G ≤ pmfExpectation p (fun z => F z * G z) := by
  rw [hmoment F, hmoment G, hmoment (fun z => F z * G z)]
  exact torusSignedJointWeight_finiteNormalizedMoment_mul_le hL hc R Q Qplus Qminus ξ F G hF hG

/-- The probability-level Lemma 18.5 transport for literal ○-increasing
observables.  Only the three moments occurring in the covariance inequality
are identified; no equality on irrelevant odd-spin test functions is needed. -/
theorem pmfExpectation_mul_le_of_evenSignedMonotone
    {L : ℕ} [NeZero L] (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (p : PMF (TorusSignedState L)) (F G : TorusSignedState L → ℝ)
    (hF : EvenSignedMonotone F) (hG : EvenSignedMonotone G)
    (hF_moment : pmfExpectation p F =
      finiteNormalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) F)
    (hG_moment : pmfExpectation p G =
      finiteNormalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) G)
    (hFG_moment : pmfExpectation p (fun z => F z * G z) =
      finiteNormalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
        (fun z => F z * G z)) :
    pmfExpectation p F * pmfExpectation p G ≤ pmfExpectation p (fun z => F z * G z) := by
  rw [hF_moment, hG_moment, hFG_moment]
  exact torusSignedJointWeight_finiteNormalizedMoment_mul_le hL hc R Q Qplus Qminus ξ F G
    (monotone_of_evenSignedMonotone hF) (monotone_of_evenSignedMonotone hG)

/-- Actual probability-level ○-FKG for the normalized pushforward of a
nonzero scalar multiple of the canonical weight. -/
theorem normalizedWeightPMF_mul_le_pushforwardWeight_smul_torusSignedJointWeight
    {L : ℕ} [NeZero L] (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (p : TorusSignedState L → TorusSignedState L) (hp : EvenSpinCollapse p)
    (k : ℝ) (hk : k ≠ 0)
    (hw : 0 ≤ pushforwardWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z))
    (hmass : 0 < finiteMass (pushforwardWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z)))
    (F G : TorusSignedState L → ℝ)
    (hF : EvenSignedMonotone F) (hG : EvenSignedMonotone G) :
    let w := pushforwardWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z)
    pmfExpectation (normalizedWeightPMF w hw hmass) F *
        pmfExpectation (normalizedWeightPMF w hw hmass) G ≤
      pmfExpectation (normalizedWeightPMF w hw hmass) (fun z => F z * G z) := by
  dsimp only
  simp_rw [pmfExpectation_normalizedWeightPMF]
  exact finiteNormalizedMoment_mul_le_pushforwardWeight_smul_torusSignedJointWeight
    hL hc R Q Qplus Qminus ξ p hp k hk F G hF hG

/-- Probability-level FKG for representative raw weights, with the uniform
collapse multiplicity and positive normalization displayed explicitly. -/
theorem normalizedWeightPMF_mul_le_collapseSectionWeight_smul_torusSignedJointWeight
    {L : ℕ} [NeZero L] (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (p : TorusSignedState L → TorusSignedState L) (hp : EvenSpinCollapse p)
    (k : ℝ) (hk : k ≠ 0) (n : ℝ) (hn : n ≠ 0)
    (hw : 0 ≤ collapseSectionWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z))
    (hmass : 0 < finiteMass (collapseSectionWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z)))
    (F G : TorusSignedState L → ℝ)
    (hF : EvenSignedMonotone F) (hG : EvenSignedMonotone G)
    (hrel : pushforwardWeight p
        (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z) =
      fun z => n * collapseSectionWeight p
        (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z) z) :
    let w := collapseSectionWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z)
    pmfExpectation (normalizedWeightPMF w hw hmass) F *
        pmfExpectation (normalizedWeightPMF w hw hmass) G ≤
      pmfExpectation (normalizedWeightPMF w hw hmass) (fun z => F z * G z) := by
  dsimp only
  simp_rw [pmfExpectation_normalizedWeightPMF]
  exact finiteNormalizedMoment_mul_le_collapseSectionWeight_smul_torusSignedJointWeight
    hL hc R Q Qplus Qminus ξ p hp k hk n hn F G hF hG hrel

/-- Actual normalized-PMF form of the cardinality-driven representative
collapse theorem. -/
theorem normalizedWeightPMF_mul_le_collapseSectionWeight_smul_torusSignedJointWeight_of_card
    {L : ℕ} [NeZero L] (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L))
    (hR : ∀ x ∈ R, EvenFace (vertexRep L x)) (ξ : Vertex L → Bool)
    (p : TorusSignedState L → TorusSignedState L) (hp : EvenSpinCollapse p)
    (hp_idem : ∀ z, p (p z) = p z) (k : ℝ) (hk : k ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hcard : ∀ z, Nat.card {x // p x = p z} = n)
    (hw : 0 ≤ collapseSectionWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z))
    (hmass : 0 < finiteMass (collapseSectionWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z)))
    (F G : TorusSignedState L → ℝ)
    (hF : EvenSignedMonotone F) (hG : EvenSignedMonotone G) :
    let w := collapseSectionWeight p
      (fun z => k * torusSignedJointWeight hL c R Q Qplus Qminus ξ z)
    pmfExpectation (normalizedWeightPMF w hw hmass) F *
        pmfExpectation (normalizedWeightPMF w hw hmass) G ≤
      pmfExpectation (normalizedWeightPMF w hw hmass) (fun z => F z * G z) := by
  dsimp only
  simp_rw [pmfExpectation_normalizedWeightPMF]
  exact finiteNormalizedMoment_mul_le_collapseSectionWeight_smul_torusSignedJointWeight_of_card
    hL hc R Q Qplus Qminus hR ξ p hp hp_idem k hk n hn hcard F G hF hG

/-- Convenience form when the whole projected measure has been identified. -/
theorem pmfExpectation_mul_le_of_normalizedMoment_eq_torusSignedJointWeight_of_evenSignedMonotone
    {L : ℕ} [NeZero L] (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (p : PMF (TorusSignedState L)) (F G : TorusSignedState L → ℝ)
    (hF : EvenSignedMonotone F) (hG : EvenSignedMonotone G)
    (hmoment : ∀ H : TorusSignedState L → ℝ,
      pmfExpectation p H =
        finiteNormalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) H) :
    pmfExpectation p F * pmfExpectation p G ≤ pmfExpectation p (fun z => F z * G z) :=
  pmfExpectation_mul_le_of_evenSignedMonotone hL hc R Q Qplus Qminus ξ p F G hF hG
    (hmoment F) (hmoment G) (hmoment (fun z => F z * G z))

end

end SquareIce.TorusLimit.DKKLMAuxiliary.Lemma18_5Transport
