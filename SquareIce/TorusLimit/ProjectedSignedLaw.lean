import SquareIce.TorusLimit.DKKLMSignedEdgeLaws
import SquareIce.TorusLimit.DKKLMConditionalTower

/-!
# The actual even-spin/signed-edge projection of the reveal-conditioned E8 law

The odd-spin coordinates are summed by the canonical fixed-even-spin fibres.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw

open InfiniteVolume OddSpinCompletion SimpleGraph
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws

variable {L : ℕ} [NeZero L]

/-- The representative of an even-spin field whose odd spins are all positive. -/
noncomputable def evenSpinRepresentative (σ : Vertex L → Bool) : Vertex L → Bool := by
  classical
  exact fun x => if EvenFace (vertexRep L x) then σ x else true

/-- A concrete height for an arbitrary even-spin prescription. -/
noncomputable def evenSpinHeight (σ : Vertex L → Bool) (x : Lattice) : ℤ := by
  classical
  exact if EvenFace x then (if σ (vertexMod L x) then 0 else 2) else 1

omit [NeZero L] in
lemma evenFace_vertexMod_iff (hL : Even L) {x y : Lattice}
    (hxy : vertexMod L x = vertexMod L y) : EvenFace x ↔ EvenFace y := by
  have hL' : Even (L : ℤ) := by exact_mod_cast hL
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.1 y.1 L).mp
    (congrArg Prod.fst hxy)
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.2 y.2 L).mp
    (congrArg Prod.snd hxy)
  have he₁ : Even (y.1 - x.1) := ha.symm ▸ hL'.mul_right a
  have he₂ : Even (y.2 - x.2) := hb.symm ▸ hL'.mul_right b
  unfold EvenFace
  rcases he₁ with ⟨a', ha'⟩
  rcases he₂ with ⟨b', hb'⟩
  exact ⟨fun ⟨k, hk⟩ => ⟨k + a' + b', by omega⟩,
    fun ⟨k, hk⟩ => ⟨k - a' - b', by omega⟩⟩

omit [NeZero L] in
lemma evenSpinHeight_oneLipschitz (σ : Vertex L → Bool) :
    OneLipschitz (evenSpinHeight σ) := by
  intro x y hxy
  by_cases hx : EvenFace x
  · have hy : OddFace y := oddFace_of_even_adjacent hxy hx
    have hy' : ¬ EvenFace y := not_evenFace_of_oddFace hy
    simp only [evenSpinHeight, if_pos hx, if_neg hy']
    cases h : σ (vertexMod L x) <;> simp
  · have hxo : OddFace x := (evenFace_or_oddFace x).resolve_left hx
    have hy : EvenFace y := evenFace_of_odd_adjacent (adjacent_symm hxy) hxo
    simp only [evenSpinHeight, if_neg hx, if_pos hy]
    cases h : σ (vertexMod L y) <;> simp

omit [NeZero L] in
lemma evenSpinHeight_zero (σ : Vertex L → Bool) :
    evenSpinHeight σ 0 = 0 ∨ evenSpinHeight σ 0 = 2 := by
  have h0 : EvenFace (0 : Lattice) := by simp [EvenFace]
  simp only [evenSpinHeight, if_pos h0]
  cases h : σ (vertexMod L 0) <;> simp

omit [NeZero L] in
lemma evenSpinHeight_periodic (hL : Even L) (σ : Vertex L → Bool)
    {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
    (8 : ℤ) ∣ evenSpinHeight σ y - evenSpinHeight σ x := by
  have hp := evenFace_vertexMod_iff (L := L) hL hxy
  by_cases hx : EvenFace x
  · have hy := hp.mp hx
    simp [evenSpinHeight, hx, hy, hxy]
  · have hy : ¬ EvenFace y := fun hy => hx (hp.mpr hy)
    simp [evenSpinHeight, hx, hy]

lemma faceSpin_evenSpinHeight (hL : Even L) (σ : Vertex L → Bool) (x : Lattice) :
    (if evenSpinRepresentative σ (vertexMod L x) then (1 : ℤ) else -1) =
      faceSpin (evenSpinHeight σ) x := by
  have hp := evenFace_vertexMod_iff (L := L) hL (vertexMod_vertexRep L (vertexMod L x)).symm
  by_cases hx : EvenFace x
  · have hx' : EvenFace (vertexRep L (vertexMod L x)) := hp.mp hx
    cases h : σ (vertexMod L x) <;>
      simp [evenSpinRepresentative, evenSpinHeight, faceSpin, hx, hx', h,
        evenSpin, signPow]
  · have hx' : ¬ EvenFace (vertexRep L (vertexMod L x)) := fun h => hx (hp.mpr h)
    simp [evenSpinRepresentative, evenSpinHeight, faceSpin, hx, hx', oddSpin, signPow]

/-- Every prescription on the even torus faces is the even-spin part of an
actual E8 spin field. -/
theorem isE8SpinField_evenSpinRepresentative (hL : Even L) (σ : Vertex L → Bool) :
    IsE8SpinField L (evenSpinRepresentative σ) := by
  refine ⟨evenSpinHeight σ, evenSpinHeight_oneLipschitz σ, evenSpinHeight_zero σ,
    (fun _ _ hxy => evenSpinHeight_periodic hL σ hxy),
    faceSpin_evenSpinHeight hL σ⟩

theorem exists_torusSpin_evenSpinRepresentative (hL : Even L) (σ : Vertex L → Bool) :
    ∃ a : E8Environment L × Bool, torusSpin a = evenSpinRepresentative σ :=
  (isE8SpinField_iff_exists_torusSpin hL _).mp
    (isE8SpinField_evenSpinRepresentative hL σ)


/-- The two signed edge fields read directly on the spin sample space. -/
noncomputable def spinSignedOpenEdges (σ : Vertex L → Bool)
    (B : Finset (Vertex L)) (sign : Bool) : Finset (Vertex L) := by
  classical
  exact B.filter fun x => σ (spinEvenEndpoints L x).1 = sign ∧
    σ (spinEvenEndpoints L x).2 = sign

/-- The auxiliary set canonically reconstructed from two signed Boolean fields. -/
noncomputable def signedAuxiliarySet (plus minus : Vertex L → Bool) : Finset (Vertex L) := by
  classical
  exact Finset.univ.filter fun x => plus x = true ∨ minus x = true

/-- Projection which sums all odd-spin completions and forgets unsigned auxiliary
multiplicities. -/
noncomputable def toSignedState (s : SpinState L) : TorusSignedState L :=
  (evenSpinRepresentative s.1,
    fun x => decide (x ∈ spinSignedOpenEdges s.1 s.2 true),
    fun x => decide (x ∈ spinSignedOpenEdges s.1 s.2 false))

/-- Necessary sign compatibility for a pair of signed edge fields. -/
def SignedEdgeReady (σ plus minus : Vertex L → Bool) : Prop :=
  (∀ x, plus x = true → σ (spinEvenEndpoints L x).1 = true ∧
      σ (spinEvenEndpoints L x).2 = true) ∧
    ∀ x, minus x = true → σ (spinEvenEndpoints L x).1 = false ∧
      σ (spinEvenEndpoints L x).2 = false

lemma evenFace_spinEvenEndpoints_fst (hL : Even L) (x : Vertex L) :
    EvenFace (vertexRep L (spinEvenEndpoints L x).1) := by
  apply (evenFace_vertexMod_iff hL (vertexMod_vertexRep L _)).mpr
  by_cases hx : EvenFace (vertexRep L x)
  · simpa only [spinEvenEndpoints, evenDiagonal, if_pos hx] using hx
  · have ho := (evenFace_or_oddFace (vertexRep L x)).resolve_left hx
    have he := evenFace_of_odd_adjacent
      (show Adjacent (vertexRep L x + (1, 0)) (vertexRep L x) from
        Or.inr (Or.inl rfl)) ho
    simpa only [spinEvenEndpoints, evenDiagonal, if_neg hx] using he

lemma evenFace_spinEvenEndpoints_snd (hL : Even L) (x : Vertex L) :
    EvenFace (vertexRep L (spinEvenEndpoints L x).2) := by
  apply (evenFace_vertexMod_iff hL (vertexMod_vertexRep L _)).mpr
  by_cases hx : EvenFace (vertexRep L x)
  · have hd : DiagonalAdjacent (vertexRep L x) (vertexRep L x + (1, 1)) := Or.inl rfl
    simpa only [spinEvenEndpoints, evenDiagonal, if_pos hx] using evenFace_of_diagonal hd hx
  · have ho := (evenFace_or_oddFace (vertexRep L x)).resolve_left hx
    have he := evenFace_of_odd_adjacent
      (show Adjacent (vertexRep L x + (0, 1)) (vertexRep L x) from
        Or.inr (Or.inr (Or.inr rfl))) ho
    simpa only [spinEvenEndpoints, evenDiagonal, if_neg hx] using he

omit [NeZero L] in
lemma sameEvenSpins_evenSpinRepresentative (σ : Vertex L → Bool) :
    SameEvenSpins σ (evenSpinRepresentative σ) := by
  intro x hx
  simp [evenSpinRepresentative, hx]

omit [NeZero L] in
@[simp] lemma evenSpinRepresentative_idem (σ : Vertex L → Bool) :
    evenSpinRepresentative (evenSpinRepresentative σ) = evenSpinRepresentative σ := by
  classical
  funext x
  by_cases hx : EvenFace (vertexRep L x) <;> simp [evenSpinRepresentative, hx]

lemma spinEvenAgreements_evenSpinRepresentative (hL : Even L) (σ : Vertex L → Bool) :
    spinEvenAgreements (evenSpinRepresentative σ) = spinEvenAgreements σ :=
  spinEvenAgreements_eq_of_sameEvenSpins hL (sameEvenSpins_evenSpinRepresentative σ)

lemma torusSignedCoupling_evenSpinRepresentative (hL : Even L) (sign : Bool)
    (Q Qs : Finset (Vertex L)) (r : ℝ) (σ : Vertex L → Bool) :
    torusSignedCoupling sign Q Qs r (evenSpinRepresentative σ) =
      torusSignedCoupling sign Q Qs r σ := by
  classical
  funext x
  have h₁ := sameEvenSpins_evenSpinRepresentative σ _ (evenFace_spinEvenEndpoints_fst hL x)
  have h₂ := sameEvenSpins_evenSpinRepresentative σ _ (evenFace_spinEvenEndpoints_snd hL x)
  simp only [spinEvenEndpoints] at h₁ h₂
  simp only [torusSignedCoupling, h₁, h₂]

lemma sameEvenSpins_of_toSignedState_eq {σ τ plus minus : Vertex L → Bool}
    {B : Finset (Vertex L)}
    (h : toSignedState (σ, B) = (τ, plus, minus)) : SameEvenSpins τ σ := by
  have hrep := congrArg (fun z : TorusSignedState L => z.1) h
  change evenSpinRepresentative σ = τ at hrep
  intro x hx
  have he := congrFun hrep x
  simp only [evenSpinRepresentative, if_pos hx] at he
  exact he.symm

lemma signedAuxiliarySet_subset_agreements {σ plus minus : Vertex L → Bool}
    (h : SignedEdgeReady σ plus minus) :
    signedAuxiliarySet plus minus ⊆ spinEvenAgreements σ := by
  classical
  intro x hx
  simp only [signedAuxiliarySet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have he : σ (spinEvenEndpoints L x).1 = σ (spinEvenEndpoints L x).2 := by
    rcases hx with hp | hm
    · obtain ⟨h₁, h₂⟩ := h.1 x hp
      rw [h₁, h₂]
    · obtain ⟨h₁, h₂⟩ := h.2 x hm
      rw [h₁, h₂]
  simpa only [spinEvenAgreements, spinEvenEndpoints, Finset.mem_filter,
    Finset.mem_univ, true_and] using he

lemma revealSourceScalar_eq_of_mem_spinEvent {σ : Vertex L → Bool}
    (R : EvenSpinReveal L) (hσ : ∀ x ∈ R.spinSupport, σ x = R.spinValue x) (r : ℝ) :
    revealSourceScalar R (spinEvenAgreements σ) r =
      revealSourceScalar R (spinEvenAgreements R.spinValue) r := by
  classical
  unfold revealSourceScalar
  have hset : R.closedEdges ∩ spinEvenAgreements σ =
      R.closedEdges ∩ spinEvenAgreements R.spinValue := by
    ext x
    by_cases hx : x ∈ R.closedEdges
    · have hxQ := (EvenSpinReveal.mem_closedEdges.mp hx).1
      obtain ⟨he₁, he₂⟩ := R.endpoints_mem x hxQ
      have h₁ := hσ _ he₁
      have h₂ := hσ _ he₂
      simp only [spinEvenEndpoints] at h₁ h₂
      simp only [Finset.mem_inter, hx, true_and, spinEvenAgreements,
        Finset.mem_filter, Finset.mem_univ]
      rw [h₁, h₂]
    · simp [hx]
  rw [hset]

lemma torusSignedJointWeight_evenSpinRepresentative (hL : Even L) (c : ℝ)
    (R : EvenSpinReveal L) (z : TorusSignedState L) :
    torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
        R.negativeEdges R.spinValue (evenSpinRepresentative z.1, z.2) =
      torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
        R.negativeEdges R.spinValue z := by
  classical
  rcases z with ⟨σ, plus, minus⟩
  simp only [torusSignedJointWeight]
  have hR : (∀ x ∈ R.spinSupport, evenSpinRepresentative σ x = R.spinValue x) ↔
      ∀ x ∈ R.spinSupport, σ x = R.spinValue x := by
    constructor <;> intro h x hx
    · rw [← h x hx]
      exact sameEvenSpins_evenSpinRepresentative σ x (R.spin_even x hx)
    · rw [← sameEvenSpins_evenSpinRepresentative σ x (R.spin_even x hx)]
      exact h x hx
  rw [if_congr hR rfl rfl]
  split
  · rw [spinEvenAgreements_evenSpinRepresentative hL]
    unfold signedProductWeight torusPlusDualIsingWeight torusMinusDualIsingWeight
    rw [torusSignedCoupling_evenSpinRepresentative hL,
      torusSignedCoupling_evenSpinRepresentative hL]
  · rfl


/-- Every nonzero raw state in a projected signed fibre has the canonical
reconstructed auxiliary set and satisfies all signed and reveal constraints. -/
lemma projected_support_spec {σ τ plus minus : Vertex L → Bool}
    {B : Finset (Vertex L)} (hL : Even L) (R : EvenSpinReveal L) (c : ℝ≥0)
    (hw : revealWeight c R (σ, B) ≠ 0)
    (hz : toSignedState (σ, B) = (τ, plus, minus)) :
    SignedEdgeReady τ plus minus ∧ SameEvenSpins τ σ ∧
      B = signedAuxiliarySet plus minus ∧
        (τ, signedAuxiliarySet plus minus) ∈ R.event := by
  classical
  have hsR : (σ, B) ∈ R.event := by
    by_contra h
    exact hw (by simp [revealWeight, h])
  have hraw : spinStateWeight c (σ, B) ≠ 0 := by
    intro h
    apply hw
    simp [revealWeight, h]
  have hadm := (e8_and_admissible_of_spinStateWeight_ne_zero c hraw).2
  have hsame := sameEvenSpins_of_toSignedState_eq hz
  have hp := congrArg (fun z : TorusSignedState L => z.2.1) hz
  have hm := congrArg (fun z : TorusSignedState L => z.2.2) hz
  change (fun x => decide (x ∈ spinSignedOpenEdges σ B true)) = plus at hp
  change (fun x => decide (x ∈ spinSignedOpenEdges σ B false)) = minus at hm
  have hB : B = signedAuxiliarySet plus minus := by
    ext x
    rw [← hp, ← hm]
    by_cases hx : x ∈ B
    · have heq := EvenSpinReveal.endpoint_spins_eq_of_open hadm hx
      cases h₁ : σ (spinEvenEndpoints L x).1 <;>
        cases h₂ : σ (spinEvenEndpoints L x).2 <;>
        simp_all [signedAuxiliarySet, spinSignedOpenEdges]
    · simp [signedAuxiliarySet, spinSignedOpenEdges, hx]
  have hready : SignedEdgeReady τ plus minus := by
    constructor
    · intro x hpx
      rw [← hp] at hpx
      have hx : x ∈ spinSignedOpenEdges σ B true := of_decide_eq_true hpx
      have hx' := (Finset.mem_filter.mp hx).2
      constructor
      · rw [hsame _ (evenFace_spinEvenEndpoints_fst hL x)]
        exact hx'.1
      · rw [hsame _ (evenFace_spinEvenEndpoints_snd hL x)]
        exact hx'.2
    · intro x hmx
      rw [← hm] at hmx
      have hx : x ∈ spinSignedOpenEdges σ B false := of_decide_eq_true hmx
      have hx' := (Finset.mem_filter.mp hx).2
      constructor
      · rw [hsame _ (evenFace_spinEvenEndpoints_fst hL x)]
        exact hx'.1
      · rw [hsame _ (evenFace_spinEvenEndpoints_snd hL x)]
        exact hx'.2
  refine ⟨hready, hsame, hB, ?_⟩
  constructor
  · intro x hx
    exact (hsame x (R.spin_even x hx)).trans (hsR.1 x hx)
  · intro q hq
    rw [← hB]
    exact hsR.2 q hq

/-- In the signed-compatible case, a fixed even-spin/canonical-auxiliary fibre
is contained in exactly one projected fibre. -/
lemma toSignedState_eq_of_fixed {σ τ plus minus : Vertex L → Bool}
    {B : Finset (Vertex L)} (hL : Even L)
    (hτ : evenSpinRepresentative τ = τ) (hsame : SameEvenSpins τ σ)
    (hB : B = signedAuxiliarySet plus minus)
    (hready : SignedEdgeReady τ plus minus) :
    toSignedState (σ, B) = (τ, plus, minus) := by
  classical
  subst B
  have hspins (sign : Bool) :
      spinSignedOpenEdges σ (signedAuxiliarySet plus minus) sign =
        spinSignedOpenEdges τ (signedAuxiliarySet plus minus) sign := by
    ext x
    have h₁ := hsame _ (evenFace_spinEvenEndpoints_fst hL x)
    have h₂ := hsame _ (evenFace_spinEvenEndpoints_snd hL x)
    simp [spinSignedOpenEdges, h₁, h₂]
  have hrep : evenSpinRepresentative σ = τ := by
    funext x
    by_cases hx : EvenFace (vertexRep L x)
    · calc
        evenSpinRepresentative σ x = σ x := by simp [evenSpinRepresentative, hx]
        _ = τ x := (hsame x hx).symm
    · have ht : τ x = true := by
        rw [← hτ]
        simp [evenSpinRepresentative, hx]
      simp [evenSpinRepresentative, hx, ht]
  change (evenSpinRepresentative σ,
    (fun x => decide (x ∈ spinSignedOpenEdges σ (signedAuxiliarySet plus minus) true)),
    (fun x => decide (x ∈ spinSignedOpenEdges σ (signedAuxiliarySet plus minus) false))) =
      (τ, plus, minus)
  apply Prod.ext
  · exact hrep
  · apply Prod.ext
    · funext x
      change decide (x ∈ spinSignedOpenEdges σ (signedAuxiliarySet plus minus) true) = plus x
      rw [hspins true]
      have hp := hready.1 x
      have hm := hready.2 x
      cases hpx : plus x <;> cases hmx : minus x <;>
        simp_all [spinSignedOpenEdges, signedAuxiliarySet]
    · funext x
      change decide (x ∈ spinSignedOpenEdges σ (signedAuxiliarySet plus minus) false) = minus x
      rw [hspins false]
      have hp := hready.1 x
      have hm := hready.2 x
      cases hpx : plus x <;> cases hmx : minus x <;>
        simp_all [spinSignedOpenEdges, signedAuxiliarySet]

lemma indicator_projected_eq_fixed {τ plus minus : Vertex L → Bool}
    (hL : Even L) (R : EvenSpinReveal L) (c : ℝ≥0)
    (hτ : evenSpinRepresentative τ = τ)
    (hready : SignedEdgeReady τ plus minus)
    (s : SpinState L) :
    (toSignedState ⁻¹' {(τ, plus, minus)}).indicator (revealWeight c R) s =
      (FixedEvenSpinEvent τ (signedAuxiliarySet plus minus)).indicator
        (revealWeight c R) s := by
  classical
  by_cases hs : s ∈ FixedEvenSpinEvent τ (signedAuxiliarySet plus minus)
  · rcases s with ⟨σ, B⟩
    have hproj := toSignedState_eq_of_fixed hL hτ hs.1 hs.2 hready
    have hz : (σ, B) ∈ toSignedState ⁻¹' {(τ, plus, minus)} := hproj
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hs]
  · by_cases hw : revealWeight c R s = 0
    · simp [Set.indicator, hw]
    · have hn : s ∉ toSignedState ⁻¹' {(τ, plus, minus)} := by
        intro hz
        apply hs
        have hspec := projected_support_spec hL R c hw hz
        exact ⟨hspec.2.1, hspec.2.2.1⟩
      simp [Set.indicator, hs, hn]

lemma finEventWeight_projected_eq_fixed {τ plus minus : Vertex L → Bool}
    (hL : Even L) (R : EvenSpinReveal L) (c : ℝ≥0)
    (hτ : evenSpinRepresentative τ = τ)
    (hready : SignedEdgeReady τ plus minus) :
    finEventWeight (revealWeight c R)
        (toSignedState ⁻¹' {(τ, plus, minus)}) =
      finEventWeight (revealWeight c R)
        (FixedEvenSpinEvent τ (signedAuxiliarySet plus minus)) := by
  classical
  unfold finEventWeight
  rw [← Finset.sum_indicator_eq_sum_filter, ← Finset.sum_indicator_eq_sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  exact indicator_projected_eq_fixed hL R c hτ hready s


lemma spinValue_endpoints_of_positiveEdges (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    {q : Vertex L} (hq : q ∈ R.positiveEdges) :
    R.spinValue (spinEvenEndpoints L q).1 = true ∧
      R.spinValue (spinEvenEndpoints L q).2 = true := by
  classical
  obtain ⟨s, hsR, hs⟩ := h
  obtain ⟨qQ, _hq, _⟩ := EvenSpinReveal.mem_positiveEdges.mp hq
  have hadm := admissible_of_mem_spinPMF_support L hL c hc hs
  obtain ⟨_hopen, h₁, h₂⟩ :=
    (EvenSpinReveal.signedOpen_positive_iff hadm hsR qQ).mpr hq
  obtain ⟨he₁, he₂⟩ := R.endpoints_mem q qQ
  exact ⟨(hsR.1 _ he₁).symm.trans h₁, (hsR.1 _ he₂).symm.trans h₂⟩

lemma spinValue_endpoints_of_negativeEdges (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    {q : Vertex L} (hq : q ∈ R.negativeEdges) :
    R.spinValue (spinEvenEndpoints L q).1 = false ∧
      R.spinValue (spinEvenEndpoints L q).2 = false := by
  classical
  obtain ⟨s, hsR, hs⟩ := h
  obtain ⟨qQ, _hq, _⟩ := EvenSpinReveal.mem_negativeEdges.mp hq
  have hadm := admissible_of_mem_spinPMF_support L hL c hc hs
  obtain ⟨_hopen, h₁, h₂⟩ :=
    (EvenSpinReveal.signedOpen_negative_iff hadm hsR qQ).mpr hq
  obtain ⟨he₁, he₂⟩ := R.endpoints_mem q qQ
  exact ⟨(hsR.1 _ he₁).symm.trans h₁, (hsR.1 _ he₂).symm.trans h₂⟩

lemma torusPlusDualIsingWeight_eq_zero_of_factor {c : ℝ}
    (hL : Even L) (R : EvenSpinReveal L) (τ bp : Vertex L → Bool) (q : Vertex L)
    (ha : torusSignedCoupling true R.edgeSupport R.positiveEdges c⁻¹ τ q = 0)
    (hb : bp q = true) :
    torusPlusDualIsingWeight hL c R.edgeSupport R.positiveEdges τ bp = 0 := by
  classical
  unfold torusPlusDualIsingWeight dualIsingWeight
  have hfac : isingEdgeFactor
      (torusSignedCoupling true R.edgeSupport R.positiveEdges c⁻¹ τ q) (bp q) = 0 := by
    simp [isingEdgeFactor, ha, hb]
  rw [Finset.prod_eq_zero (Finset.mem_univ q) hfac, mul_zero]

lemma torusMinusDualIsingWeight_eq_zero_of_factor {c : ℝ}
    (hL : Even L) (R : EvenSpinReveal L) (τ bm : Vertex L → Bool) (q : Vertex L)
    (ha : torusSignedCoupling false R.edgeSupport R.negativeEdges c⁻¹ τ q = 0)
    (hb : bm q = true) :
    torusMinusDualIsingWeight hL c R.edgeSupport R.negativeEdges τ bm = 0 := by
  classical
  unfold torusMinusDualIsingWeight dualIsingWeight
  have hfac : isingEdgeFactor
      (torusSignedCoupling false R.edgeSupport R.negativeEdges c⁻¹ τ q) (bm q) = 0 := by
    simp [isingEdgeFactor, ha, hb]
  rw [Finset.prod_eq_zero (Finset.mem_univ q) hfac, mul_zero]

lemma torusPlusDualIsingWeight_eq_zero_of_closed {c : ℝ}
    (hL : Even L) (R : EvenSpinReveal L) (τ bp : Vertex L → Bool) {q : Vertex L}
    (_hq : q ∈ R.edgeSupport) (hqp : q ∈ R.positiveEdges) (hb : bp q = false) :
    torusPlusDualIsingWeight hL c R.edgeSupport R.positiveEdges τ bp = 0 := by
  classical
  unfold torusPlusDualIsingWeight dualIsingWeight
  have hc : torusSignedCoupling true R.edgeSupport R.positiveEdges c⁻¹ τ q = 1 := by
    simp [torusSignedCoupling, hqp]
  have hfac : isingEdgeFactor
      (torusSignedCoupling true R.edgeSupport R.positiveEdges c⁻¹ τ q) (bp q) = 0 := by
    simp [isingEdgeFactor, hc, hb]
  rw [Finset.prod_eq_zero (Finset.mem_univ q) hfac, mul_zero]

lemma torusMinusDualIsingWeight_eq_zero_of_closed {c : ℝ}
    (hL : Even L) (R : EvenSpinReveal L) (τ bm : Vertex L → Bool) {q : Vertex L}
    (_hq : q ∈ R.edgeSupport) (hqm : q ∈ R.negativeEdges) (hb : bm q = false) :
    torusMinusDualIsingWeight hL c R.edgeSupport R.negativeEdges τ bm = 0 := by
  classical
  unfold torusMinusDualIsingWeight dualIsingWeight
  have hc : torusSignedCoupling false R.edgeSupport R.negativeEdges c⁻¹ τ q = 1 := by
    simp [torusSignedCoupling, hqm]
  have hfac : isingEdgeFactor
      (torusSignedCoupling false R.edgeSupport R.negativeEdges c⁻¹ τ q) (bm q) = 0 := by
    simp [isingEdgeFactor, hc, hb]
  rw [Finset.prod_eq_zero (Finset.mem_univ q) hfac, mul_zero]

lemma torusSignedJointWeight_eq_zero_of_plus {c : ℝ}
    (hL : Even L) (R : EvenSpinReveal L) (τ bp bm : Vertex L → Bool)
    (_hσ : ∀ x ∈ R.spinSupport, τ x = R.spinValue x)
    (hp : torusPlusDualIsingWeight hL c R.edgeSupport R.positiveEdges τ bp = 0) :
    torusSignedJointWeight hL c R.spinSupport R.edgeSupport
      R.positiveEdges R.negativeEdges R.spinValue (τ, bp, bm) = 0 := by
  classical
  simp [torusSignedJointWeight, signedProductWeight, hp]

lemma torusSignedJointWeight_eq_zero_of_minus {c : ℝ}
    (hL : Even L) (R : EvenSpinReveal L) (τ bp bm : Vertex L → Bool)
    (_hσ : ∀ x ∈ R.spinSupport, τ x = R.spinValue x)
    (hm : torusMinusDualIsingWeight hL c R.edgeSupport R.negativeEdges τ bm = 0) :
    torusSignedJointWeight hL c R.spinSupport R.edgeSupport
      R.positiveEdges R.negativeEdges R.spinValue (τ, bp, bm) = 0 := by
  classical
  simp [torusSignedJointWeight, signedProductWeight, hm]

lemma torusPlusDualIsingWeight_eq_zero_of_not_ready (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (τ bp : Vertex L → Bool)
    (hσ : ∀ x ∈ R.spinSupport, τ x = R.spinValue x) {q : Vertex L}
    (hq : bp q = true)
    (hn : ¬(τ (spinEvenEndpoints L q).1 = true ∧ τ (spinEvenEndpoints L q).2 = true)) :
    torusPlusDualIsingWeight hL (c : ℝ) R.edgeSupport R.positiveEdges τ bp = 0 := by
  by_cases hqp : q ∈ R.positiveEdges
  · obtain ⟨h₁, h₂⟩ := spinValue_endpoints_of_positiveEdges L hL c hc R h hqp
    obtain ⟨qQ, _, _⟩ := EvenSpinReveal.mem_positiveEdges.mp hqp
    obtain ⟨he₁, he₂⟩ := R.endpoints_mem q qQ
    exact (hn ⟨(hσ _ he₁).trans h₁, (hσ _ he₂).trans h₂⟩).elim
  by_cases hqQ : q ∈ R.edgeSupport
  · exact torusPlusDualIsingWeight_eq_zero_of_factor hL R τ bp q
      (by simp [torusSignedCoupling, hqQ, hqp]) hq
  · apply torusPlusDualIsingWeight_eq_zero_of_factor hL R τ bp q _ hq
    rw [torusSignedCoupling_of_notMem true R.edgeSupport R.positiveEdges _ _ hqQ hqp,
      torusSignedCoupling_empty]
    by_cases hgood : τ (spinEvenEndpoints L q).1 = true ∧
        τ (spinEvenEndpoints L q).2 = true
    · exact (hn hgood).elim
    · simp only [spinEvenEndpoints] at hgood
      rw [if_neg hgood]

lemma torusMinusDualIsingWeight_eq_zero_of_not_ready (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (τ bm : Vertex L → Bool)
    (hσ : ∀ x ∈ R.spinSupport, τ x = R.spinValue x) {q : Vertex L}
    (hq : bm q = true)
    (hn : ¬(τ (spinEvenEndpoints L q).1 = false ∧ τ (spinEvenEndpoints L q).2 = false)) :
    torusMinusDualIsingWeight hL (c : ℝ) R.edgeSupport R.negativeEdges τ bm = 0 := by
  by_cases hqm : q ∈ R.negativeEdges
  · obtain ⟨h₁, h₂⟩ := spinValue_endpoints_of_negativeEdges L hL c hc R h hqm
    obtain ⟨qQ, _, _⟩ := EvenSpinReveal.mem_negativeEdges.mp hqm
    obtain ⟨he₁, he₂⟩ := R.endpoints_mem q qQ
    exact (hn ⟨(hσ _ he₁).trans h₁, (hσ _ he₂).trans h₂⟩).elim
  by_cases hqQ : q ∈ R.edgeSupport
  · exact torusMinusDualIsingWeight_eq_zero_of_factor hL R τ bm q
      (by simp [torusSignedCoupling, hqQ, hqm]) hq
  · apply torusMinusDualIsingWeight_eq_zero_of_factor hL R τ bm q _ hq
    rw [torusSignedCoupling_of_notMem false R.edgeSupport R.negativeEdges _ _ hqQ hqm,
      torusSignedCoupling_empty]
    by_cases hgood : τ (spinEvenEndpoints L q).1 = false ∧
        τ (spinEvenEndpoints L q).2 = false
    · exact (hn hgood).elim
    · simp only [spinEvenEndpoints] at hgood
      rw [if_neg hgood]

lemma torusSignedJointWeight_eq_zero_of_not_ready (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (τ bp bm : Vertex L → Bool)
    (hσ : ∀ x ∈ R.spinSupport, τ x = R.spinValue x)
    (hn : ¬ SignedEdgeReady τ bp bm) :
    torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
      R.negativeEdges R.spinValue (τ, bp, bm) = 0 := by
  classical
  unfold SignedEdgeReady at hn
  by_cases hp : ∀ x, bp x = true → τ (spinEvenEndpoints L x).1 = true ∧
      τ (spinEvenEndpoints L x).2 = true
  · have hm : ¬∀ x, bm x = true → τ (spinEvenEndpoints L x).1 = false ∧
        τ (spinEvenEndpoints L x).2 = false := by
      intro hm
      exact hn ⟨hp, hm⟩
    obtain ⟨q, hq⟩ := not_forall.mp hm
    have hq' : bm q = true := by
      by_contra hb
      apply hq
      intro h
      contradiction
    have hn' : ¬(τ (spinEvenEndpoints L q).1 = false ∧
        τ (spinEvenEndpoints L q).2 = false) := by
      intro h
      apply hq
      intro _
      exact h
    exact torusSignedJointWeight_eq_zero_of_minus hL R τ bp bm hσ
      (torusMinusDualIsingWeight_eq_zero_of_not_ready L hL c hc R h τ bm hσ hq' hn')
  · obtain ⟨q, hq⟩ := not_forall.mp hp
    have hq' : bp q = true := by
      by_contra hb
      apply hq
      intro h
      contradiction
    have hn' : ¬(τ (spinEvenEndpoints L q).1 = true ∧
        τ (spinEvenEndpoints L q).2 = true) := by
      intro h
      apply hq
      intro _
      exact h
    exact torusSignedJointWeight_eq_zero_of_plus hL R τ bp bm hσ
      (torusPlusDualIsingWeight_eq_zero_of_not_ready L hL c hc R h τ bp hσ hq' hn')

lemma torusSignedJointWeight_eq_zero_of_not_edgeEvent {c : ℝ}
    (hL : Even L) (R : EvenSpinReveal L) (τ bp bm : Vertex L → Bool)
    (hσ : ∀ x ∈ R.spinSupport, τ x = R.spinValue x)
    (hn : ¬∀ q ∈ R.edgeSupport,
      decide (q ∈ signedAuxiliarySet bp bm) = R.edgeValue q) :
    torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
      R.negativeEdges R.spinValue (τ, bp, bm) = 0 := by
  classical
  obtain ⟨q, hq⟩ := not_forall.mp hn
  have hqQ : q ∈ R.edgeSupport := by
    by_contra hnot
    apply hq
    intro h
    contradiction
  have hq' : ¬decide (q ∈ signedAuxiliarySet bp bm) = R.edgeValue q := by
    intro heq
    apply hq
    intro _
    exact heq
  clear hq
  cases hv : R.edgeValue q
  · have hqB : q ∈ signedAuxiliarySet bp bm := by
      by_contra hn
      apply hq'
      simp [hn, hv]
    have hqc : q ∈ R.closedEdges := EvenSpinReveal.mem_closedEdges.mpr ⟨hqQ, hv⟩
    have hqp : q ∉ R.positiveEdges := fun hp =>
      Finset.disjoint_left.mp R.disjoint_positive_closed hp hqc
    have hqm : q ∉ R.negativeEdges := fun hm =>
      Finset.disjoint_left.mp R.disjoint_negative_closed hm hqc
    simp only [signedAuxiliarySet, Finset.mem_filter, Finset.mem_univ, true_and] at hqB
    rcases hqB with hp | hm
    · exact torusSignedJointWeight_eq_zero_of_plus hL R τ bp bm hσ
        (torusPlusDualIsingWeight_eq_zero_of_factor hL R τ bp q
          (by simp [torusSignedCoupling, hqQ, hqp]) hp)
    · exact torusSignedJointWeight_eq_zero_of_minus hL R τ bp bm hσ
        (torusMinusDualIsingWeight_eq_zero_of_factor hL R τ bm q
          (by simp [torusSignedCoupling, hqQ, hqm]) hm)
  · have hqB : q ∉ signedAuxiliarySet bp bm := by
      intro hm
      apply hq'
      simp [hm, hv]
    have hbp : bp q = false := by
      cases hb : bp q <;> simp_all [signedAuxiliarySet]
    have hbm : bm q = false := by
      cases hb : bm q <;> simp_all [signedAuxiliarySet]
    rcases EvenSpinReveal.mem_signed_partition hqQ with hp | hm | hc'
    · exact torusSignedJointWeight_eq_zero_of_plus hL R τ bp bm hσ
        (torusPlusDualIsingWeight_eq_zero_of_closed hL R τ bp hqQ hp hbp)
    · exact torusSignedJointWeight_eq_zero_of_minus hL R τ bp bm hσ
        (torusMinusDualIsingWeight_eq_zero_of_closed hL R τ bm hqQ hm hbm)
    · rw [EvenSpinReveal.mem_closedEdges] at hc'
      simp [hv] at hc'

lemma finEventWeight_projected_eq_zero_of_not_spec {τ bp bm : Vertex L → Bool}
    (hL : Even L) (R : EvenSpinReveal L) (c : ℝ≥0)
    (hn : ¬(SignedEdgeReady τ bp bm ∧
      (τ, signedAuxiliarySet bp bm) ∈ R.event)) :
    finEventWeight (revealWeight c R) (toSignedState ⁻¹' {(τ, bp, bm)}) = 0 := by
  classical
  unfold finEventWeight
  apply Finset.sum_eq_zero
  intro s hs
  by_contra hw
  apply hn
  have hz : toSignedState s = (τ, bp, bm) := (Finset.mem_filter.mp hs).2
  exact (projected_support_spec hL R c hw hz).elim
    (fun hready hrest => ⟨hready, hrest.2.2⟩)


/-- The reveal-only scalar separating the raw E8 numerator from the canonical
joint weight. -/
noncomputable def revealProjectionScalar (R : EvenSpinReveal L) (c : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * revealSourceScalar R (spinEvenAgreements R.spinValue) c⁻¹

lemma revealProjectionScalar_nonneg {c : ℝ} (hc : 1 ≤ c) (R : EvenSpinReveal L) :
    0 ≤ revealProjectionScalar R c := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hr0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0
  have hr1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  unfold revealProjectionScalar revealSourceScalar
  exact mul_nonneg (by norm_num)
    (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (sub_nonneg.mpr hr1) _))

lemma torusSignedJointWeight_eq_zero_of_not_spec (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (τ bp bm : Vertex L → Bool)
    (hn : ¬(SignedEdgeReady τ bp bm ∧
      (τ, signedAuxiliarySet bp bm) ∈ R.event)) :
    torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
      R.negativeEdges R.spinValue (τ, bp, bm) = 0 := by
  classical
  by_cases hσ : ∀ x ∈ R.spinSupport, τ x = R.spinValue x
  · by_cases hready : SignedEdgeReady τ bp bm
    · apply torusSignedJointWeight_eq_zero_of_not_edgeEvent hL R τ bp bm hσ
      intro hQ
      exact hn ⟨hready, hσ, hQ⟩
    · exact torusSignedJointWeight_eq_zero_of_not_ready L hL c hc R h τ bp bm hσ hready
  · unfold torusSignedJointWeight
    rw [if_neg hσ]

lemma finEventWeight_fixed_eq_scalar_joint {σ bp bm : Vertex L → Bool}
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (hspec : SignedEdgeReady (evenSpinRepresentative σ) bp bm ∧
      (evenSpinRepresentative σ, signedAuxiliarySet bp bm) ∈ R.event) :
    ((finEventWeight (revealWeight c R) (FixedEvenSpinEvent (evenSpinRepresentative σ)
      (signedAuxiliarySet bp bm)) : ℝ≥0) : ℝ) =
      revealProjectionScalar R (c : ℝ) *
        torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
          R.negativeEdges R.spinValue (evenSpinRepresentative σ, bp, bm) := by
  classical
  rcases hspec with ⟨hready, hR⟩
  let B := signedAuxiliarySet bp bm
  let τ := evenSpinRepresentative σ
  obtain ⟨a, ha⟩ := exists_torusSpin_evenSpinRepresentative hL σ
  have hBA' : B ⊆ evenAgreements a.1.1 := by
    have hsub := signedAuxiliarySet_subset_agreements hready
    change B ⊆ spinEvenAgreements (evenSpinRepresentative σ) at hsub
    rw [← ha, spinEvenAgreements_torusSpin hL a] at hsub
    exact hsub
  have hpop : openPlusEdges a B = spinSignedOpenEdges τ B true := by
    ext x
    simp only [mem_openPlusEdges, spinSignedOpenEdges, Finset.mem_filter]
    rw [ha]
    rfl
  have hpm : openMinusEdges a B = spinSignedOpenEdges τ B false := by
    ext x
    simp only [mem_openMinusEdges, spinSignedOpenEdges, Finset.mem_filter]
    rw [ha]
    rfl
  have hproj := toSignedState_eq_of_fixed hL (evenSpinRepresentative_idem σ)
    (fun x _ => rfl) (rfl : B = B) hready
  have hbp : edgeState (openPlusEdges a B) = bp := by
    rw [hpop]
    exact congrArg (fun z : TorusSignedState L => z.2.1) hproj
  have hbm : edgeState (openMinusEdges a B) = bm := by
    rw [hpm]
    exact congrArg (fun z : TorusSignedState L => z.2.2) hproj
  have hspin : ∀ x ∈ R.spinSupport, torusSpin a x = R.spinValue x := by
    rw [ha]
    exact hR.1
  have hf := coe_finEventWeight_reveal_fixedEvenSpin_eq_dualIsingWeight
    hL R c hc a hBA' hspin hR.2
  have hA : evenAgreements a.1.1 = spinEvenAgreements τ := by
    rw [← spinEvenAgreements_torusSpin hL a, ha]
  rw [hbp, hbm, hA, ha] at hf
  have hS := revealSourceScalar_eq_of_mem_spinEvent R hR.1 (c : ℝ)⁻¹
  have hσ : ∀ x ∈ R.spinSupport, evenSpinRepresentative σ x = R.spinValue x := hR.1
  change ((finEventWeight (revealWeight c R) (FixedEvenSpinEvent τ B) : ℝ≥0) : ℝ) = _
  rw [hf]
  simp only [torusSignedJointWeight, signedProductWeight,
    torusPlusDualIsingWeight, torusMinusDualIsingWeight, revealProjectionScalar]
  rw [if_pos hσ, hS]
  ring

lemma finEventWeight_projected_eq_scalar_joint (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (σ bp bm : Vertex L → Bool) :
    ((finEventWeight (revealWeight c R) (toSignedState ⁻¹'
      {(evenSpinRepresentative σ, bp, bm)}) : ℝ≥0) : ℝ) =
      revealProjectionScalar R (c : ℝ) *
        torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
          R.negativeEdges R.spinValue (evenSpinRepresentative σ, bp, bm) := by
  classical
  by_cases hspec : SignedEdgeReady (evenSpinRepresentative σ) bp bm ∧
      (evenSpinRepresentative σ, signedAuxiliarySet bp bm) ∈ R.event
  · rw [finEventWeight_projected_eq_fixed hL R c (evenSpinRepresentative_idem σ) hspec.1]
    exact finEventWeight_fixed_eq_scalar_joint hL c hc R hspec
  · rw [finEventWeight_projected_eq_zero_of_not_spec hL R c hspec,
      torusSignedJointWeight_eq_zero_of_not_spec L hL c hc R h _ _ _ hspec]
    simp



/-- The canonical weight on the actual range of the even-spin projection.
Odd coordinates outside that range would be spurious duplicates. -/
noncomputable def projectedTorusSignedJointWeight (hL : Even L) (c : ℝ)
    (R : EvenSpinReveal L) (z : TorusSignedState L) : ℝ :=
  if evenSpinRepresentative z.1 = z.1 then
    torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
      R.negativeEdges R.spinValue z else 0

lemma projectedTorusSignedJointWeight_nonneg (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (z : TorusSignedState L) :
    0 ≤ projectedTorusSignedJointWeight hL c R z := by
  unfold projectedTorusSignedJointWeight
  split
  · exact torusSignedJointWeight_nonneg hL hc R.spinSupport R.edgeSupport
      R.positiveEdges R.negativeEdges R.spinValue z
  · exact le_rfl

lemma finEventWeight_projected_eq_scalar_joint' (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (z : TorusSignedState L) :
    ((finEventWeight (revealWeight c R) (toSignedState ⁻¹' {z}) : ℝ≥0) : ℝ) =
      revealProjectionScalar R (c : ℝ) * projectedTorusSignedJointWeight hL (c : ℝ) R z := by
  classical
  rcases z with ⟨σ, bp, bm⟩
  by_cases hσ : evenSpinRepresentative σ = σ
  · rw [projectedTorusSignedJointWeight, if_pos hσ]
    have htuple : (evenSpinRepresentative σ, bp, bm) = (σ, bp, bm) := by rw [hσ]
    have hset := congrArg (fun z : TorusSignedState L =>
      toSignedState ⁻¹' ({z} : Set (TorusSignedState L))) htuple
    calc
      ((finEventWeight (revealWeight c R) (toSignedState ⁻¹' {(σ, bp, bm)}) : ℝ≥0) : ℝ) =
          ((finEventWeight (revealWeight c R)
            (toSignedState ⁻¹' {(evenSpinRepresentative σ, bp, bm)}) : ℝ≥0) : ℝ) :=
        congrArg (fun E : Set (SpinState L) =>
          ((finEventWeight (revealWeight c R) E : ℝ≥0) : ℝ)) hset.symm
      _ = revealProjectionScalar R (c : ℝ) *
          torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
            R.negativeEdges R.spinValue (evenSpinRepresentative σ, bp, bm) :=
        finEventWeight_projected_eq_scalar_joint L hL c hc R h σ bp bm
      _ = _ := by rw [htuple]
  · have hempty : toSignedState ⁻¹' {(σ, bp, bm)} = (∅ : Set (SpinState L)) := by
      ext s
      constructor
      · intro hs
        have hs' : toSignedState s = (σ, bp, bm) := hs
        have hfst := congrArg (fun z : TorusSignedState L => z.1) hs'
        change evenSpinRepresentative s.1 = σ at hfst
        apply hσ
        rw [← hfst, evenSpinRepresentative_idem]
      · intro hs
        simp at hs
    simp [hempty, finEventWeight, projectedTorusSignedJointWeight, hσ]

lemma sum_finEventWeight_projected (L : ℕ) [NeZero L]
    (R : EvenSpinReveal L) (c : ℝ≥0) :
    (∑ z : TorusSignedState L,
      finEventWeight (revealWeight c R) (toSignedState ⁻¹' {z})) = revealNormalizer L c R := by
  classical
  simpa only [finEventWeight, revealNormalizer, Set.mem_preimage, Set.mem_singleton_iff] using
    (Finset.sum_fiberwise (Finset.univ : Finset (SpinState L))
      (toSignedState (L := L)) (revealWeight c R))

lemma revealNormalizer_eq_scalar_mul_totalMass (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    (revealNormalizer L c R : ℝ) = revealProjectionScalar R (c : ℝ) *
      totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) := by
  classical
  let W := projectedTorusSignedJointWeight hL (c : ℝ) R
  have hs := sum_finEventWeight_projected L R c
  calc
    (revealNormalizer L c R : ℝ) =
        ∑ z : TorusSignedState L,
          ((finEventWeight (revealWeight c R) (toSignedState ⁻¹' {z}) : ℝ≥0) : ℝ) := by
      exact_mod_cast hs.symm
    _ = ∑ z : TorusSignedState L, revealProjectionScalar R (c : ℝ) * W z := by
      apply Finset.sum_congr rfl
      intro z _
      exact finEventWeight_projected_eq_scalar_joint' L hL c hc R h z
    _ = revealProjectionScalar R (c : ℝ) * ∑ z : TorusSignedState L, W z := by
      rw [Finset.mul_sum]
    _ = revealProjectionScalar R (c : ℝ) * totalMass W := by
      rw [totalMass_eq_sum_weight]

lemma totalMass_projectedTorusSignedJointWeight_pos (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    0 < totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) := by
  classical
  obtain ⟨s, hsR, hs⟩ := h
  have hraw : spinStateWeight c s ≠ 0 := (spinPMF_ne_zero_iff L hL c hc s).mp hs
  have hw : 0 < revealWeight c R s := (revealWeight_pos_iff c R s).mpr
    ⟨hsR, pos_iff_ne_zero.mpr hraw⟩
  have hsproj : s ∈ toSignedState ⁻¹' {toSignedState s} := rfl
  have hfin : 0 < finEventWeight (revealWeight c R)
      (toSignedState ⁻¹' {toSignedState s}) :=
    finEventWeight_pos_of_mem _ _ hsproj hw
  have hformula := finEventWeight_projected_eq_scalar_joint' L hL c hc R ⟨s, hsR, hs⟩
    (toSignedState s)
  have hprod : 0 < revealProjectionScalar R (c : ℝ) *
      projectedTorusSignedJointWeight hL (c : ℝ) R (toSignedState s) := by
    rw [← hformula]
    exact_mod_cast hfin
  have hW : 0 < projectedTorusSignedJointWeight hL (c : ℝ) R (toSignedState s) := by
    by_contra hn
    have hzero : projectedTorusSignedJointWeight hL (c : ℝ) R (toSignedState s) = 0 :=
      le_antisymm (le_of_not_gt hn)
        (projectedTorusSignedJointWeight_nonneg hL (by exact_mod_cast hc) R _)
    rw [hzero, mul_zero] at hprod
    exact (lt_irrefl 0 hprod)
  rw [totalMass_eq_sum_weight]
  apply Finset.sum_pos'
  · intro z _
    exact projectedTorusSignedJointWeight_nonneg hL (by exact_mod_cast hc) R z
  · exact ⟨toSignedState s, Finset.mem_univ _, hW⟩

lemma revealProjectionScalar_pos (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    0 < revealProjectionScalar R (c : ℝ) := by
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hN : 0 < (revealNormalizer L c R : ℝ) := by
    exact_mod_cast ((exists_support_reveal_iff L hL c hc R).mp h)
  by_contra hn
  have hK0 : revealProjectionScalar R (c : ℝ) = 0 :=
    le_antisymm (le_of_not_gt hn) (revealProjectionScalar_nonneg hc' R)
  have heq := revealNormalizer_eq_scalar_mul_totalMass L hL c hc R h
  rw [hK0, zero_mul] at heq
  linarith

lemma tsum_ofReal_projectedTorusSignedJointWeight (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R : EvenSpinReveal L) :
    (∑' z : TorusSignedState L,
      ENNReal.ofReal (projectedTorusSignedJointWeight hL c R z)) =
      ENNReal.ofReal (totalMass (projectedTorusSignedJointWeight hL c R)) := by
  classical
  rw [tsum_fintype, totalMass_eq_sum_weight]
  exact (ENNReal.ofReal_sum_of_nonneg fun z _ =>
    projectedTorusSignedJointWeight_nonneg hL hc R z).symm

/-- Normalized canonical weight on precisely the range of the actual projection. -/
noncomputable def normalizedProjectedTorusSignedPMF (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    PMF (TorusSignedState L) :=
  PMF.normalize (fun z => ENNReal.ofReal (projectedTorusSignedJointWeight hL (c : ℝ) R z))
    (by
      rw [tsum_ofReal_projectedTorusSignedJointWeight hL (by exact_mod_cast hc) R]
      exact (ENNReal.ofReal_pos.mpr
        (totalMass_projectedTorusSignedJointWeight_pos L hL c hc R h)).ne')
    (by
      rw [tsum_ofReal_projectedTorusSignedJointWeight hL (by exact_mod_cast hc) R]
      exact ENNReal.ofReal_ne_top)

lemma map_filter_reveal_apply_raw (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (z : TorusSignedState L) :
    ((spinPMF L c hc).filter R.event h).map toSignedState z =
      (finEventWeight (revealWeight c R) (toSignedState ⁻¹' {z}) : ℝ≥0∞) /
        (revealNormalizer L c R : ℝ≥0∞) := by
  classical
  have hm := tsum_indicator_of_apply_eq_weight ((spinPMF L c hc).filter R.event h)
    (revealWeight c R) (revealNormalizer L c R)
    (filter_revealEvent_apply L hL c hc R h) (toSignedState ⁻¹' {z})
  rw [PMF.map_apply]
  refine (tsum_congr (fun a => ?_)).trans hm
  by_cases hz : z = toSignedState a
  · have hz' : toSignedState a = z := hz.symm
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    rw [if_pos hz, if_pos hz']
  · have hz' : ¬toSignedState a = z := fun h => hz h.symm
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    rw [if_neg hz, if_neg hz']

/-- The actual reveal-conditioned projected E8 law is the normalized canonical
joint weight on its exact even-spin range, with no duplicated odd coordinates. -/
theorem map_filter_reveal_eq_normalizedProjectedTorusSignedPMF (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    ((spinPMF L c hc).filter R.event h).map toSignedState =
      normalizedProjectedTorusSignedPMF L hL c hc R h := by
  classical
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  let W := projectedTorusSignedJointWeight hL (c : ℝ) R
  let K := revealProjectionScalar R (c : ℝ)
  let N := (revealNormalizer L c R : ℝ)
  let T := totalMass W
  have hNT : N = K * T := revealNormalizer_eq_scalar_mul_totalMass L hL c hc R h
  have hK : 0 < K := revealProjectionScalar_pos L hL c hc R h
  have hT : 0 < T := totalMass_projectedTorusSignedJointWeight_pos L hL c hc R h
  apply PMF.ext
  intro z
  apply (ENNReal.toReal_eq_toReal_iff'
    (x := (((spinPMF L c hc).filter R.event h).map toSignedState) z)
    (y := (normalizedProjectedTorusSignedPMF L hL c hc R h) z)
    (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z)).mp
  rw [map_filter_reveal_apply_raw L hL c hc R h z]
  unfold normalizedProjectedTorusSignedPMF
  rw [PMF.normalize_apply, tsum_ofReal_projectedTorusSignedJointWeight hL hc' R]
  have hW : 0 ≤ W z := projectedTorusSignedJointWeight_nonneg hL hc' R z
  have hraw := finEventWeight_projected_eq_scalar_joint' L hL c hc R h z
  rw [ENNReal.toReal_div, ENNReal.coe_toReal, hraw]
  change (K * W z) / N = (ENNReal.ofReal (W z) * (ENNReal.ofReal T)⁻¹).toReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hW, ENNReal.toReal_ofReal hT.le]
  rw [hNT]
  field_simp


/-- The exact range of the even-spin representative, as a distributive
sublattice of the full Boolean spin fields. -/
def normalizedEvenSpinSublattice (L : ℕ) [NeZero L] :
    Sublattice (Vertex L → Bool) where
  carrier := {σ | evenSpinRepresentative σ = σ}
  supClosed' := by
    intro σ hσ τ hτ
    funext x
    by_cases hx : EvenFace (vertexRep L x)
    · simp [evenSpinRepresentative, hx]
    · have hs : σ x = true := by
        rw [← hσ]
        simp [evenSpinRepresentative, hx]
      have ht : τ x = true := by
        rw [← hτ]
        simp [evenSpinRepresentative, hx]
      simp [evenSpinRepresentative, hx, hs, ht, Pi.sup_apply]
  infClosed' := by
    intro σ hσ τ hτ
    funext x
    by_cases hx : EvenFace (vertexRep L x)
    · simp [evenSpinRepresentative, hx]
    · have hs : σ x = true := by
        rw [← hσ]
        simp [evenSpinRepresentative, hx]
      have ht : τ x = true := by
        rw [← hτ]
        simp [evenSpinRepresentative, hx]
      simp [evenSpinRepresentative, hx, hs, ht, Pi.inf_apply]

noncomputable instance normalizedEvenSpinSublatticeFintype (L : ℕ) [NeZero L] :
    Fintype (normalizedEvenSpinSublattice L) := by
  classical
  exact Fintype.ofFinite _

/-- The duplicate-free actual carrier for the projected signed law. -/
abbrev ProjectedSignedState (L : ℕ) [NeZero L] :=
  normalizedEvenSpinSublattice L × (Vertex L → Bool) × OrderDual (Vertex L → Bool)

/-- Inclusion of the duplicate-free carrier into the full Boolean carrier. -/
def projectedSignedStateInclusion (z : ProjectedSignedState L) : TorusSignedState L :=
  (z.1.1, z.2)

/-- The actual projection with the normalized-spin condition in its type. -/
noncomputable def toProjectedSignedState (s : SpinState L) : ProjectedSignedState L :=
  (⟨evenSpinRepresentative s.1, evenSpinRepresentative_idem s.1⟩,
    fun x => decide (x ∈ spinSignedOpenEdges s.1 s.2 true),
    fun x => decide (x ∈ spinSignedOpenEdges s.1 s.2 false))

lemma projectedTorusSignedJointWeight_totalMass_eq_spinRestrict (hL : Even L)
    (c : ℝ) (R : EvenSpinReveal L) :
    totalMass (projectedTorusSignedJointWeight hL c R) =
      totalMass (spinRestrictWeight (normalizedEvenSpinSublattice L)
        (torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
          R.negativeEdges R.spinValue)) := by
  classical
  rw [totalMass_eq_sum_weight, totalMass_eq_sum_weight, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  let q := fun σ : Vertex L → Bool => ∑ e : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
    projectedTorusSignedJointWeight hL c R (σ, e)
  calc
    (∑ σ : Vertex L → Bool, q σ) =
        ∑ σ ∈ Finset.univ.filter (fun σ => σ ∈ normalizedEvenSpinSublattice L), q σ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro σ _ hσ
      have hmem : σ ∉ normalizedEvenSpinSublattice L := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hσ
      change ¬evenSpinRepresentative σ = σ at hmem
      have hn : ¬evenSpinRepresentative σ = σ := hmem
      apply Finset.sum_eq_zero
      intro e _
      simp [projectedTorusSignedJointWeight, hn]
    _ = ∑ σ ∈ Finset.univ.filter (fun σ => σ ∈ normalizedEvenSpinSublattice L),
        ∑ e : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
          torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
            R.negativeEdges R.spinValue (σ, e) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      have hmem := (Finset.mem_filter.mp hσ).2
      change evenSpinRepresentative σ = σ at hmem
      have hnorm : evenSpinRepresentative σ = σ := hmem
      apply Finset.sum_congr rfl
      intro e _
      simp [projectedTorusSignedJointWeight, hnorm]
    _ = ∑ σ : normalizedEvenSpinSublattice L,
        ∑ e : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
          torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
            R.negativeEdges R.spinValue (σ.1, e) := by
      apply Finset.sum_subtype
      intro σ
      simp

lemma totalMass_spinRestrict_projected_pos (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    0 < totalMass (spinRestrictWeight (normalizedEvenSpinSublattice L)
      (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
        R.negativeEdges R.spinValue)) := by
  rw [← projectedTorusSignedJointWeight_totalMass_eq_spinRestrict]
  exact totalMass_projectedTorusSignedJointWeight_pos L hL c hc R h

lemma tsum_ofReal_spinRestrict_projected (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) :
    (∑' z : ProjectedSignedState L, ENNReal.ofReal
      (spinRestrictWeight (normalizedEvenSpinSublattice L)
        (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
          R.negativeEdges R.spinValue) z)) =
      ENNReal.ofReal (totalMass (spinRestrictWeight (normalizedEvenSpinSublattice L)
        (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
          R.negativeEdges R.spinValue))) := by
  classical
  rw [tsum_fintype, totalMass_eq_sum_weight]
  exact (ENNReal.ofReal_sum_of_nonneg fun z _ =>
    torusSignedJointWeight_nonneg hL (by exact_mod_cast hc) R.spinSupport R.edgeSupport
      R.positiveEdges R.negativeEdges R.spinValue _).symm

/-- Canonical normalized PMF on the duplicate-free signed carrier. -/
noncomputable def normalizedProjectedSignedSubtypePMF (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    PMF (ProjectedSignedState L) := by
  classical
  exact PMF.normalize (fun z => ENNReal.ofReal
    (spinRestrictWeight (normalizedEvenSpinSublattice L)
      (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
        R.negativeEdges R.spinValue) z))
    (by
      rw [tsum_ofReal_spinRestrict_projected L hL c hc R]
      exact (ENNReal.ofReal_pos.mpr (totalMass_spinRestrict_projected_pos L hL c hc R h)).ne')
    (by
      rw [tsum_ofReal_spinRestrict_projected L hL c hc R]
      exact ENNReal.ofReal_ne_top)

lemma normalizedProjectedSignedSubtypePMF_apply (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (z : ProjectedSignedState L) :
    normalizedProjectedSignedSubtypePMF L hL c hc R h z =
      ENNReal.ofReal (spinRestrictWeight (normalizedEvenSpinSublattice L)
        (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
          R.negativeEdges R.spinValue) z /
        totalMass (spinRestrictWeight (normalizedEvenSpinSublattice L)
          (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
            R.negativeEdges R.spinValue))) := by
  classical
  unfold normalizedProjectedSignedSubtypePMF
  rw [PMF.normalize_apply, tsum_ofReal_spinRestrict_projected L hL c hc R,
    ENNReal.ofReal_div_of_pos (totalMass_spinRestrict_projected_pos L hL c hc R h),
    div_eq_mul_inv]

lemma finEventWeight_projectedSubtype_eq_full (R : EvenSpinReveal L) (c : ℝ≥0)
    (z : ProjectedSignedState L) :
    finEventWeight (revealWeight c R) (toProjectedSignedState ⁻¹' {z}) =
      finEventWeight (revealWeight c R)
        (toSignedState ⁻¹' {projectedSignedStateInclusion z}) := by
  classical
  congr 1
  ext s
  change (toProjectedSignedState s = z) ↔
    (toSignedState s = projectedSignedStateInclusion z)
  constructor
  · intro hs
    apply Prod.ext
    · exact congrArg (fun z : ProjectedSignedState L => z.1.1) hs
    · exact congrArg (fun z : ProjectedSignedState L => z.2) hs
  · intro hs
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : TorusSignedState L => z.1) hs
    · exact congrArg (fun z : TorusSignedState L => z.2) hs

lemma finEventWeight_projectedSubtype_eq_scalar (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (z : ProjectedSignedState L) :
    ((finEventWeight (revealWeight c R) (toProjectedSignedState ⁻¹' {z}) : ℝ≥0) : ℝ) =
      revealProjectionScalar R (c : ℝ) *
        spinRestrictWeight (normalizedEvenSpinSublattice L)
          (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
            R.negativeEdges R.spinValue) z := by
  rw [finEventWeight_projectedSubtype_eq_full,
    finEventWeight_projected_eq_scalar_joint' L hL c hc R h]
  have hn : evenSpinRepresentative z.1.1 = z.1.1 := z.1.2
  simp [projectedTorusSignedJointWeight, projectedSignedStateInclusion,
    spinRestrictWeight, hn]

lemma revealNormalizer_eq_scalar_mul_subtypeTotal (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    (revealNormalizer L c R : ℝ) = revealProjectionScalar R (c : ℝ) *
      totalMass (spinRestrictWeight (normalizedEvenSpinSublattice L)
        (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
          R.negativeEdges R.spinValue)) := by
  rw [← projectedTorusSignedJointWeight_totalMass_eq_spinRestrict]
  exact revealNormalizer_eq_scalar_mul_totalMass L hL c hc R h

lemma map_filter_reveal_subtype_apply_raw (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (z : ProjectedSignedState L) :
    ((spinPMF L c hc).filter R.event h).map toProjectedSignedState z =
      (finEventWeight (revealWeight c R) (toProjectedSignedState ⁻¹' {z}) : ℝ≥0∞) /
        (revealNormalizer L c R : ℝ≥0∞) := by
  classical
  have hm := tsum_indicator_of_apply_eq_weight ((spinPMF L c hc).filter R.event h)
    (revealWeight c R) (revealNormalizer L c R)
    (filter_revealEvent_apply L hL c hc R h) (toProjectedSignedState ⁻¹' {z})
  rw [PMF.map_apply]
  refine (tsum_congr (fun s => ?_)).trans hm
  by_cases hz : z = toProjectedSignedState s
  · have hz' : toProjectedSignedState s = z := hz.symm
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    rw [if_pos hz, if_pos hz']
  · have hz' : ¬toProjectedSignedState s = z := fun hs => hz hs.symm
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    rw [if_neg hz, if_neg hz']

/-- Actual PMF equality on the duplicate-free even-spin/signed-edge carrier;
the target is literally the canonical `spinRestrictWeight` normal law. -/
theorem map_filter_reveal_eq_normalizedProjectedSignedSubtypePMF (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    ((spinPMF L c hc).filter R.event h).map toProjectedSignedState =
      normalizedProjectedSignedSubtypePMF L hL c hc R h := by
  classical
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  let W := spinRestrictWeight (normalizedEvenSpinSublattice L)
    (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
      R.negativeEdges R.spinValue)
  let K := revealProjectionScalar R (c : ℝ)
  let N := (revealNormalizer L c R : ℝ)
  let T := totalMass W
  have hNT : N = K * T := revealNormalizer_eq_scalar_mul_subtypeTotal L hL c hc R h
  have hK : 0 < K := revealProjectionScalar_pos L hL c hc R h
  have hT : 0 < T := totalMass_spinRestrict_projected_pos L hL c hc R h
  apply PMF.ext
  intro z
  apply (ENNReal.toReal_eq_toReal_iff'
    (x := (((spinPMF L c hc).filter R.event h).map toProjectedSignedState) z)
    (y := (normalizedProjectedSignedSubtypePMF L hL c hc R h) z)
    (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z)).mp
  rw [map_filter_reveal_subtype_apply_raw L hL c hc R h z]
  unfold normalizedProjectedSignedSubtypePMF
  rw [PMF.normalize_apply, tsum_ofReal_spinRestrict_projected L hL c hc R]
  have hW : 0 ≤ W z := torusSignedJointWeight_nonneg hL hc' R.spinSupport
    R.edgeSupport R.positiveEdges R.negativeEdges R.spinValue _
  have hraw := finEventWeight_projectedSubtype_eq_scalar L hL c hc R h z
  rw [ENNReal.toReal_div, ENNReal.coe_toReal, hraw]
  change (K * W z) / N = (ENNReal.ofReal (W z) * (ENNReal.ofReal T)⁻¹).toReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hW, ENNReal.toReal_ofReal hT.le, hNT]
  field_simp

end SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw
