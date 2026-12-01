import SquareIce.Probability.DCKMODomainChange

set_option warningAsError true

/-!
# A non-frozen nested-domain client for DCKMO comparison

A five-face chain has its final even face frozen to zero.  The inner domain
is the first four faces and its least nonnegative boundary on the odd
separating face is one.  The inner level-three event and outer level-one
event both contain an explicit signed configuration.  The example also has
an inner configuration outside the level-three event, so it is not a frozen
or universal-event test.
-/

open scoped BigOperators
open MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.Client

open SquareIce.RaySpinka.DCKMOBoundaryPushing
open SquareIce.RaySpinka.DCKMOBoundaryPushing.NonnegativeExactBoundary

noncomputable section

/-- The five chain coordinates. -/
def chainZero : Lattice := (0, 0)
def chainOne : Lattice := (1, 0)
def chainTwo : Lattice := (2, 0)
def chainThree : Lattice := (3, 0)
def chainFour : Lattice := (4, 0)

/-- Four inner faces and a fifth, exterior face. -/
def chainInner : Set Lattice := {chainZero, chainOne, chainTwo, chainThree}
def chainOuter : Set Lattice := {chainZero, chainOne, chainTwo, chainThree, chainFour}

/-- The named inner and outer vertices. -/
def innerZero : chainInner := ⟨chainZero, by simp [chainInner]⟩
def innerOne : chainInner := ⟨chainOne, by simp [chainInner]⟩
def innerTwo : chainInner := ⟨chainTwo, by simp [chainInner]⟩
def innerThree : chainInner := ⟨chainThree, by simp [chainInner]⟩
def outerFour : chainOuter := ⟨chainFour, by simp [chainOuter]⟩

noncomputable instance chainInnerFintype : Fintype chainInner := by
  classical
  unfold chainInner
  infer_instance

noncomputable instance chainOuterFintype : Fintype chainOuter := by
  classical
  unfold chainOuter
  infer_instance

/-- Inclusion of the actual nested face sets. -/
lemma chainInner_subset_chainOuter : chainInner ⊆ chainOuter := by
  intro v hv
  simp only [chainInner, chainOuter, Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
  tauto

private lemma inner_cases (v : chainInner) :
    v = innerZero ∨ v = innerOne ∨ v = innerTwo ∨ v = innerThree := by
  have hv := v.2
  simp only [chainInner, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with hv | hv | hv | hv
  · exact Or.inl (Subtype.ext hv)
  · exact Or.inr (Or.inl (Subtype.ext hv))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext hv)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext hv)))

private lemma outer_cases (v : chainOuter) :
    v.1 = chainZero ∨ v.1 = chainOne ∨ v.1 = chainTwo ∨
      v.1 = chainThree ∨ v.1 = chainFour := by
  simpa only [chainOuter, Set.mem_insert_iff, Set.mem_singleton_iff] using v.2

private lemma innerOddParity : OddParityPropagating chainInner := by
  intro v hv
  rcases inner_cases v with rfl | rfl | rfl | rfl
  · norm_num [innerZero, chainZero, EvenVertex] at hv
  · refine ⟨innerTwo, by norm_num [innerTwo, chainTwo, EvenVertex], Or.inl ?_⟩
    norm_num [innerOne, innerTwo, chainOne, chainTwo, east]
  · norm_num [innerTwo, chainTwo, EvenVertex] at hv
  · refine ⟨innerTwo, by norm_num [innerTwo, chainTwo, EvenVertex], Or.inr (Or.inl ?_)⟩
    norm_num [innerTwo, innerThree, chainTwo, chainThree, east]

private lemma outerOddParity : OddParityPropagating chainOuter := by
  intro v hv
  rcases outer_cases v with hv0 | hv0 | hv0 | hv0 | hv0
  · exact False.elim (hv (by norm_num [chainZero, EvenVertex, hv0]))
  · let u : chainOuter := ⟨chainTwo, by simp [chainOuter]⟩
    refine ⟨u, by norm_num [u, chainTwo, EvenVertex], Or.inl ?_⟩
    rw [hv0]
    norm_num [u, chainOne, chainTwo, east]
  · exact False.elim (hv (by norm_num [chainTwo, EvenVertex, hv0]))
  · let u : chainOuter := ⟨chainTwo, by simp [chainOuter]⟩
    refine ⟨u, by norm_num [u, chainTwo, EvenVertex], Or.inr (Or.inl ?_)⟩
    rw [hv0]
    norm_num [u, chainTwo, chainThree, east]
  · exact False.elim (hv (by norm_num [chainFour, EvenVertex, hv0]))

/-- The exact inner least-boundary candidate and the outer frozen end. -/
def chainInnerBoundary : NonnegativeExactBoundary chainInner where
  B := {innerThree}
  ξ _ := 1
  nonneg _ _ := by norm_num

def chainOuterBoundary : NonnegativeExactBoundary chainOuter where
  B := {outerFour}
  ξ _ := 0
  nonneg _ _ := by norm_num

private def descendingHeight (D : Set Lattice) (c : ℤ) (hc : Even c) : PlanarHeight D where
  val v := c - (v.1.1 + v.1.2)
  property := by
    constructor
    · intro u v huv
      change |(c - (u.1.1 + u.1.2)) - (c - (v.1.1 + v.1.2))| = 1
      rcases huv with huv | huv | huv | huv
      · rw [huv]
        norm_num [east]
      · rw [← huv]
        norm_num [east]
      · rw [huv]
        norm_num [north]
      · rw [← huv]
        norm_num [north]
    · intro v hv
      exact Even.sub hc hv

private def ascendingHeight (D : Set Lattice) (c : ℤ) (hc : Even c) : PlanarHeight D where
  val v := v.1.1 + v.1.2 + c
  property := by
    constructor
    · intro u v huv
      change |(u.1.1 + u.1.2 + c) - (v.1.1 + v.1.2 + c)| = 1
      rcases huv with huv | huv | huv | huv
      · rw [huv]
        norm_num [east]
      · rw [← huv]
        norm_num [east]
      · rw [huv]
        norm_num [north]
      · rw [← huv]
        norm_num [north]
    · intro v hv
      exact Even.add hv hc

/-- Heights `(4,3,2,1)` inside and `(4,3,2,1,0)` outside. -/
def chainInnerHigh : SignedHom chainInnerBoundary.data :=
  ⟨descendingHeight chainInner 4 (by decide),
    (chainInnerBoundary.signedCondition_data_iff _).mpr (by
      intro v hv
      have hv' : v = innerThree := by simpa [chainInnerBoundary] using hv
      subst v
      norm_num [chainInnerBoundary, descendingHeight, innerThree, chainThree])⟩

def chainOuterHigh : SignedHom chainOuterBoundary.data :=
  ⟨descendingHeight chainOuter 4 (by decide),
    (chainOuterBoundary.signedCondition_data_iff _).mpr (by
      intro v hv
      have hv' : v = outerFour := by simpa [chainOuterBoundary] using hv
      subst v
      norm_num [chainOuterBoundary, descendingHeight, outerFour, chainFour])⟩

/-- A second inner completion, with heights `(-2,-1,0,1)`. -/
def chainInnerLow : SignedHom chainInnerBoundary.data :=
  ⟨ascendingHeight chainInner (-2) (by decide),
    (chainInnerBoundary.signedCondition_data_iff _).mpr (by
      intro v hv
      have hv' : v = innerThree := by simpa [chainInnerBoundary] using hv
      subst v
      norm_num [chainInnerBoundary, ascendingHeight, innerThree, chainThree])⟩

private lemma step_bounds {D : Set Lattice} (h : PlanarHeight D) {u v : D}
    (huv : ColoringAdjacent u.1 v.1) :
    -1 ≤ h.1 u - h.1 v ∧ h.1 u - h.1 v ≤ 1 := by
  exact (abs_le).mp (h.2.1 huv).le

private lemma inner_height_bounds (h : SignedHom chainInnerBoundary.data) (v : chainInner) :
    -4 ≤ h.1.1 v ∧ h.1.1 v ≤ 4 := by
  have hb := (chainInnerBoundary.signedCondition_data_iff h.1).mp h.2 innerThree
    (by simp [chainInnerBoundary])
  change h.1.1 innerThree = 1 at hb
  have h23 := step_bounds h.1 (u := innerTwo) (v := innerThree) (Or.inl (by
    norm_num [innerTwo, innerThree, chainTwo, chainThree, east]))
  have h12 := step_bounds h.1 (u := innerOne) (v := innerTwo) (Or.inl (by
    norm_num [innerOne, innerTwo, chainOne, chainTwo, east]))
  have h01 := step_bounds h.1 (u := innerZero) (v := innerOne) (Or.inl (by
    norm_num [innerZero, innerOne, chainZero, chainOne, east]))
  rw [hb] at h23
  rcases inner_cases v with rfl | rfl | rfl | rfl <;> constructor <;> omega

private lemma outer_height_bounds (h : SignedHom chainOuterBoundary.data) (v : chainOuter) :
    -4 ≤ h.1.1 v ∧ h.1.1 v ≤ 4 := by
  have hb := (chainOuterBoundary.signedCondition_data_iff h.1).mp h.2 outerFour
    (by simp [chainOuterBoundary])
  change h.1.1 outerFour = 0 at hb
  let o0 : chainOuter := ⟨chainZero, by simp [chainOuter]⟩
  let o1 : chainOuter := ⟨chainOne, by simp [chainOuter]⟩
  let o2 : chainOuter := ⟨chainTwo, by simp [chainOuter]⟩
  let o3 : chainOuter := ⟨chainThree, by simp [chainOuter]⟩
  have h34 := step_bounds h.1 (u := o3) (v := outerFour) (Or.inl (by
    norm_num [o3, outerFour, chainThree, chainFour, east]))
  have h23 := step_bounds h.1 (u := o2) (v := o3) (Or.inl (by
    norm_num [o2, o3, chainTwo, chainThree, east]))
  have h12 := step_bounds h.1 (u := o1) (v := o2) (Or.inl (by
    norm_num [o1, o2, chainOne, chainTwo, east]))
  have h01 := step_bounds h.1 (u := o0) (v := o1) (Or.inl (by
    norm_num [o0, o1, chainZero, chainOne, east]))
  rw [hb] at h34
  rcases outer_cases v with hv | hv | hv | hv | hv
  · have hv' : v = o0 := Subtype.ext hv
    subst v
    constructor <;> omega
  · have hv' : v = o1 := Subtype.ext hv
    subst v
    constructor <;> omega
  · have hv' : v = o2 := Subtype.ext hv
    subst v
    constructor <;> omega
  · have hv' : v = o3 := Subtype.ext hv
    subst v
    constructor <;> omega
  · have hv' : v = outerFour := Subtype.ext hv
    subst v
    constructor <;> omega

private instance chainInnerFinite : Finite (SignedHom chainInnerBoundary.data) := by
  let code : SignedHom chainInnerBoundary.data →
      (chainInner → ↥(Finset.Icc (-4 : ℤ) 4)) := fun h v =>
    ⟨h.1.1 v, Finset.mem_Icc.mpr (inner_height_bounds h v)⟩
  apply Finite.of_injective code
  intro h g heq
  apply Subtype.ext
  apply Subtype.ext
  funext v
  exact congrArg Subtype.val (congrFun heq v)

private instance chainOuterFinite : Finite (SignedHom chainOuterBoundary.data) := by
  let code : SignedHom chainOuterBoundary.data →
      (chainOuter → ↥(Finset.Icc (-4 : ℤ) 4)) := fun h v =>
    ⟨h.1.1 v, Finset.mem_Icc.mpr (outer_height_bounds h v)⟩
  apply Finite.of_injective code
  intro h g heq
  apply Subtype.ext
  apply Subtype.ext
  funext v
  exact congrArg Subtype.val (congrFun heq v)

private instance chainInnerAdmissible : Admissible chainInnerBoundary.data where
  finite := chainInnerFinite
  nonempty := ⟨chainInnerHigh⟩

private instance chainOuterAdmissible : Admissible chainOuterBoundary.data where
  finite := chainOuterFinite
  nonempty := ⟨chainOuterHigh⟩

private lemma inclusion_not_mem_outerBoundary (u : chainInner) :
    Set.inclusion chainInner_subset_chainOuter u ∉ chainOuterBoundary.B := by
  rcases inner_cases u with rfl | rfl | rfl | rfl <;>
    norm_num [chainOuterBoundary, outerFour, innerZero, innerOne, innerTwo,
      innerThree, chainZero, chainOne, chainTwo, chainThree, chainFour]

/-- Every outer-boundary face inside the inner domain lies in its separating
boundary; here the premise is empty because only `chainFour` is frozen. -/
lemma chainSharedBoundary (u : chainInner)
    (hu : Set.inclusion chainInner_subset_chainOuter u ∈ chainOuterBoundary.B) :
    u ∈ chainInnerBoundary.B :=
  False.elim (inclusion_not_mem_outerBoundary u hu)

/-- The unique face incident to the exterior is the odd separating face. -/
lemma chainSeparatingBoundary (u : chainInner) (v : chainOuter)
    (hv : v.1 ∉ chainInner) (huv : ColoringAdjacent u.1 v.1) :
    u ∈ chainInnerBoundary.B := by
  have hv4 : v.1 = chainFour := by
    rcases outer_cases v with hv0 | hv0 | hv0 | hv0 | hv0
    · exact False.elim (hv (by rw [hv0]; simp [chainInner]))
    · exact False.elim (hv (by rw [hv0]; simp [chainInner]))
    · exact False.elim (hv (by rw [hv0]; simp [chainInner]))
    · exact False.elim (hv (by rw [hv0]; simp [chainInner]))
    · exact hv0
  rw [hv4] at huv
  rcases inner_cases u with rfl | rfl | rfl | rfl
  · norm_num [innerZero, chainZero, chainFour, ColoringAdjacent, east, north] at huv
  · norm_num [innerOne, chainOne, chainFour, ColoringAdjacent, east, north] at huv
  · norm_num [innerTwo, chainTwo, chainFour, ColoringAdjacent, east, north] at huv
  · simp [chainInnerBoundary]

/-- The one-valued odd separating boundary is genuinely the least
nonnegative admissible boundary agreeing with the outer boundary. -/
lemma chainMinimalBoundary :
    IsMinimalRestrictedBoundary chainOuterBoundary chainInner_subset_chainOuter
      chainInnerBoundary := by
  constructor
  · intro v hv hshared
    exact False.elim (inclusion_not_mem_outerBoundary v hshared)
  · intro g hgnonneg _ v hv
    have hv' : v = innerThree := by simpa [chainInnerBoundary] using hv
    subst v
    change 1 ≤ g.1 innerThree
    have hg0 := hgnonneg innerThree (by simp [chainInnerBoundary])
    have hodd := odd_height_value_of_oddParityPropagating innerOddParity g innerThree
      (by norm_num [innerThree, chainThree, EvenVertex])
    rcases hodd with ⟨n, hn⟩
    omega

/-- The inner level-three singleton event and its literal outer image at
level one. -/
def chainInnerCrossingEvent : Set (SignedHom chainInnerBoundary.data) :=
  posCrossingEvent {innerOne} {innerOne} {innerOne} (planarGraph chainInner).Adj
    (fun (h : SignedHom chainInnerBoundary.data) v => h.1.1 v) (1 + 2)

def chainOuterCrossingEvent : Set (SignedHom chainOuterBoundary.data) :=
  posCrossingEvent
    (Set.inclusion chainInner_subset_chainOuter '' {innerOne})
    (Set.inclusion chainInner_subset_chainOuter '' {innerOne})
    (Set.inclusion chainInner_subset_chainOuter '' {innerOne})
    (planarGraph chainOuter).Adj
    (fun (h : SignedHom chainOuterBoundary.data) v => h.1.1 v) 1

/-- The general Corollary 2.7 client is an actual nested-domain comparison. -/
theorem chain_domainChange_comparison :
    (planarSignedUniformMeasure chainInnerBoundary.data).real chainInnerCrossingEvent ≤
      2 * (planarSignedUniformMeasure chainOuterBoundary.data).real chainOuterCrossingEvent := by
  exact minimalBoundaryCrossingProbability_le_two_mul_outer chainOuterBoundary
    outerOddParity chainInner_subset_chainOuter chainInnerBoundary chainMinimalBoundary
    chainSeparatingBoundary chainSharedBoundary {innerOne} {innerOne} {innerOne} 1 (by norm_num)

/-- The explicit high chain belongs to the inner level-three event. -/
lemma chainInnerHigh_mem : chainInnerHigh ∈ chainInnerCrossingEvent := by
  refine ⟨[innerOne], by simp, by simp, by simp, ?_, by simp⟩
  intro v hv
  simp only [List.mem_singleton] at hv
  subst v
  exact ⟨Set.mem_singleton _, by
    norm_num [chainInnerHigh, descendingHeight, innerOne, chainOne]⟩

/-- Its outer extension belongs to the outer level-one event. -/
lemma chainOuterHigh_mem : chainOuterHigh ∈ chainOuterCrossingEvent := by
  let u := Set.inclusion chainInner_subset_chainOuter innerOne
  refine ⟨[u], by simp, by simp [u], by simp [u], ?_, by simp⟩
  intro v hv
  simp only [List.mem_singleton] at hv
  subst v
  exact ⟨by simp [u], by norm_num [chainOuterHigh, descendingHeight, u, innerOne, chainOne]⟩

/-- The second completion rules out a universal inner crossing event. -/
lemma chainInnerLow_not_mem : chainInnerLow ∉ chainInnerCrossingEvent := by
  rintro ⟨γ, hne, hhead, _, hmem, _⟩
  have hthreshold := (hmem (γ.head hne) (List.head_mem hne)).2
  have heq : γ.head hne = innerOne := by simpa [chainInnerCrossingEvent] using hhead
  rw [heq] at hthreshold
  norm_num [chainInnerCrossingEvent, chainInnerLow, ascendingHeight,
    innerOne, chainOne] at hthreshold

private theorem uniform_probability_pos_of_mem {D : Set Lattice} [Fintype D]
    {C : PlanarBoundaryData D} [Admissible C] {A : Set (SignedHom C)} {h : SignedHom C}
    (hh : h ∈ A) : 0 < (planarSignedUniformMeasure C).real A := by
  rw [planarSignedUniformMeasure_real]
  apply div_pos
  · have hsingle : eventIndicator A h ≤ ∑ k : SignedHom C, eventIndicator A k := by
      apply Finset.single_le_sum
        (fun x _ => by unfold eventIndicator; split <;> norm_num) (Finset.mem_univ h)
    rw [eventIndicator_of_mem hh] at hsingle
    exact lt_of_lt_of_le zero_lt_one hsingle
  · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (SignedHom C))

/-- Both sides of the comparison are genuinely nonzero. -/
theorem chainInnerCrossing_probability_pos : 0 <
    (planarSignedUniformMeasure chainInnerBoundary.data).real chainInnerCrossingEvent :=
  uniform_probability_pos_of_mem chainInnerHigh_mem

theorem chainOuterCrossing_probability_pos : 0 <
    (planarSignedUniformMeasure chainOuterBoundary.data).real chainOuterCrossingEvent :=
  uniform_probability_pos_of_mem chainOuterHigh_mem

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing.Client
