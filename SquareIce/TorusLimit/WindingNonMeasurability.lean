import SquareIce.TorusLimit.DKKLMOddSpinCompletionCount

open scoped BigOperators ENNReal NNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.WindingNonMeasurability

open InfiniteVolume

/-- The four-periodic triangle wave with values `0,1,2,1`. -/
def triangle (z : ℤ) : ℤ := |(z + 1) % 4 - 1|

lemma triangle_zero : triangle 0 = 0 := by norm_num [triangle]
lemma triangle_one : triangle 1 = 1 := by norm_num [triangle]
lemma triangle_two : triangle 2 = 2 := by norm_num [triangle]
lemma triangle_three : triangle 3 = 1 := by norm_num [triangle]

lemma triangle_add_four_mul (z k : ℤ) : triangle (z + 4 * k) = triangle z := by
  unfold triangle
  have hmod : (z + 4 * k + 1) % 4 = (z + 1) % 4 := by omega
  rw [hmod]

lemma abs_triangle_succ_sub (z : ℤ) : |triangle (z + 1) - triangle z| = 1 := by
  have hl : 0 ≤ z % 4 := Int.emod_nonneg z (by norm_num)
  have hu : z % 4 < 4 := Int.emod_lt_of_pos z (by norm_num)
  have hr : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;>
    norm_num [triangle, Int.add_emod, hr, Int.emod_eq_of_lt]

lemma abs_triangle_prev_sub (z : ℤ) : |triangle (z - 1) - triangle z| = 1 := by
  have h := abs_triangle_succ_sub (z - 1)
  rw [show z - 1 + 1 = z by ring] at h
  rwa [abs_sub_comm]

/-- A zero-winding diagonal height; its values along `x+y` are
`0,-1,-2,-1` modulo four. -/
def periodicHeight (x : Lattice) : ℤ := -triangle (x.1 + x.2)

lemma periodicHeight_zero : periodicHeight 0 = 0 := by
  norm_num [periodicHeight, triangle]

lemma periodicHeight_oneLipschitz : OneLipschitz periodicHeight := by
  intro x y hxy
  have hs (z : ℤ) :
      |-triangle (z + 1) - -triangle z| = 1 := by
    rw [show -triangle (z + 1) - -triangle z =
      -(triangle (z + 1) - triangle z) by ring, abs_neg]
    exact abs_triangle_succ_sub z
  have hp (z : ℤ) :
      |-triangle (z - 1) - -triangle z| = 1 := by
    rw [show -triangle (z - 1) - -triangle z =
      -(triangle (z - 1) - triangle z) by ring, abs_neg]
    exact abs_triangle_prev_sub z
  rcases hxy with hxy | hxy | hxy | hxy
  · subst y
    rw [abs_sub_comm]
    simpa [periodicHeight, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hs (x.1 + x.2)
  · have hy : y = x - (1, 0) := by rw [hxy]; abel
    subst y
    rw [abs_sub_comm]
    simpa [periodicHeight, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hp (x.1 + x.2)
  · subst y
    rw [abs_sub_comm]
    simpa [periodicHeight, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hs (x.1 + x.2)
  · have hy : y = x - (0, 1) := by rw [hxy]; abel
    subst y
    rw [abs_sub_comm]
    simpa [periodicHeight, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hp (x.1 + x.2)

lemma periodicHeight_eq_add_periods (x : Lattice) (a b : ℤ) :
    periodicHeight (x + (8 * a, 8 * b)) = periodicHeight x := by
  change -triangle ((x.1 + 8 * a) + (x.2 + 8 * b)) = -triangle (x.1 + x.2)
  rw [show x.1 + 8 * a + (x.2 + 8 * b) =
    (x.1 + x.2) + 4 * (2 * a + 2 * b) by ring, triangle_add_four_mul]

/-- On even faces, the periodic and linear diagonal heights have equal spins. -/
lemma evenSpin_periodicHeight_eq_diagonalHeight {x : Lattice} (hx : EvenFace x) :
    evenSpin periodicHeight x = evenSpin diagonalHeight x := by
  change signPow ((-triangle (x.1 + x.2)) / 2) = signPow ((x.1 + x.2) / 2)
  symm
  apply signPow_eq_of_even_sub
  have hl : 0 ≤ (x.1 + x.2) % 4 := Int.emod_nonneg _ (by norm_num)
  have hu : (x.1 + x.2) % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have hr : (x.1 + x.2) % 4 = 0 ∨ (x.1 + x.2) % 4 = 1 ∨
    (x.1 + x.2) % 4 = 2 ∨ (x.1 + x.2) % 4 = 3 := by omega
  rw [EvenFace, Int.even_iff] at hx
  rcases hr with hr | hr | hr | hr
  · refine ⟨(x.1 + x.2) / 4, ?_⟩
    have ht : triangle (x.1 + x.2) = 0 := by
      norm_num [triangle, Int.add_emod, hr, Int.emod_eq_of_lt]
    rw [ht]
    omega
  · omega
  · refine ⟨(x.1 + x.2 + 2) / 4, ?_⟩
    have ht : triangle (x.1 + x.2) = 2 := by
      norm_num [triangle, Int.add_emod, hr, Int.emod_eq_of_lt]
    rw [ht]
    omega
  · omega

lemma periodicHeight_eq_of_vertexMod_eq {x y : Lattice}
    (hxy : vertexMod 8 x = vertexMod 8 y) : periodicHeight y = periodicHeight x := by
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.1 y.1 8).mp
    (congrArg Prod.fst hxy)
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.2 y.2 8).mp
    (congrArg Prod.snd hxy)
  have hy : y = x + (8 * a, 8 * b) := by
    apply Prod.ext <;> dsimp <;> omega
  rw [hy, periodicHeight_eq_add_periods]

lemma eight_dvd_diagonalHeight_sub_of_vertexMod_eq {x y : Lattice}
    (hxy : vertexMod 8 x = vertexMod 8 y) :
    (8 : ℤ) ∣ diagonalHeight y - diagonalHeight x := by
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.1 y.1 8).mp
    (congrArg Prod.fst hxy)
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.2 y.2 8).mp
    (congrArg Prod.snd hxy)
  refine ⟨a + b, ?_⟩
  change y.1 + y.2 - (x.1 + x.2) = 8 * (a + b)
  omega

/-- Any one-Lipschitz height whose lifts of the same torus face differ by
multiples of eight determines an actual torus environment. -/
lemma exists_iceEnvironment_periodicLift_eq {L : ℕ} [NeZero L]
    (h : Lattice → ℤ) (hh : OneLipschitz h)
    (he : ∀ x y, vertexMod L x = vertexMod L y → (8 : ℤ) ∣ h y - h x) :
    ∃ ω : IceEnvironment L, periodicLift ω = arrowOfHeight h hh := by
  classical
  let Ω := arrowOfHeight h hh
  have hstable (i : Axis) {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
      arrow i Ω x = arrow i Ω y := by
    have hmain := he x y hxy
    have hoff (v : Lattice) : (8 : ℤ) ∣ h (y - v) - h (x - v) := by
      apply he
      rw [vertexMod_sub, vertexMod_sub, hxy]
    have hdiv : (8 : ℤ) ∣ arrow i Ω y - arrow i Ω x := by
      fin_cases i
      · change (8 : ℤ) ∣ (h y - h (y - (0, 1))) - (h x - h (x - (0, 1)))
        rw [show (h y - h (y - (0, 1))) - (h x - h (x - (0, 1))) =
          (h y - h x) - (h (y - (0, 1)) - h (x - (0, 1))) by ring]
        exact dvd_sub hmain (hoff (0, 1))
      · change (8 : ℤ) ∣ (h (y - (1, 0)) - h y) - (h (x - (1, 0)) - h x)
        rw [show (h (y - (1, 0)) - h y) - (h (x - (1, 0)) - h x) =
          (h (y - (1, 0)) - h (x - (1, 0))) - (h y - h x) by ring]
        exact dvd_sub (hoff (1, 0)) hmain
    obtain ⟨k, hk⟩ := hdiv
    have hx := arrow_pm i Ω x
    have hy := arrow_pm i Ω y
    omega
  let cfg : Configuration L := ⟨fun v i => arrowOfInteger (arrow i Ω (vertexRep L v))⟩
  have hc (v : Vertex L) (i : Axis) :
      arrowIntValue (cfg.arrow v i) = arrow i Ω (vertexRep L v) :=
    arrowIntValue_arrowOfInteger (arrow_pm i Ω (vertexRep L v))
  have hice : IceConfiguration cfg := by
    intro v
    have hp (i : Axis) : arrow i Ω (vertexRep L (v - step L i)) =
        arrow i Ω (vertexRep L v - InfiniteVolume.step i) := by
      apply hstable i
      rw [vertexMod_vertexRep, vertexMod_sub, vertexMod_vertexRep, vertexMod_step]
    simp only [IceAt, Fin.sum_univ_two, ← coe_arrowIntValue, hc, hp]
    have hi := Ω.ice (vertexRep L v)
    exact_mod_cast hi
  refine ⟨⟨cfg, hice⟩, ?_⟩
  apply Environment.ext <;> funext x
  · change arrowIntValue (cfg.arrow (vertexMod L x) 0) = arrow 0 Ω x
    rw [hc]
    exact hstable 0 (vertexMod_vertexRep _ _)
  · change arrowIntValue (cfg.arrow (vertexMod L x) 1) = arrow 1 Ω x
    rw [hc]
    exact hstable 1 (vertexMod_vertexRep _ _)

lemma normalizedHeight_periodicLift_eq_of_height {L : ℕ} [NeZero L]
    {h : Lattice → ℤ} {hh : OneLipschitz h} (h0 : h 0 = 0)
    {ω : IceEnvironment L} (hω : periodicLift ω = arrowOfHeight h hh) :
    normalizedHeight (periodicLift ω) = h := by
  symm
  apply normalizedHeight_unique h0
  intro x
  rw [hω]
  exact arrowOfHeight_rep h hh x

/-- Two realized E8/square-ice states on the literal eight-torus have the
same even spins and the same open even edges, but exactly one has both
windings zero. -/
theorem exists_states_sameEvenSpins_edges_winding_collision :
    ∃ a b : State 8, a.2 = b.2 ∧
      SameEvenSpins (torusSpin a.1) (torusSpin b.1) ∧
      a ∈ zeroWindingEvent 8 ∧ b ∉ zeroWindingEvent 8 ∧
      stateWeight 1 a = 1 ∧ stateWeight 1 b = 1 := by
  classical
  have hp8 : ∀ x y, vertexMod 8 x = vertexMod 8 y →
      (8 : ℤ) ∣ periodicHeight y - periodicHeight x := by
    intro x y hxy
    rw [periodicHeight_eq_of_vertexMod_eq hxy]
    simp
  obtain ⟨ω, hω⟩ := exists_iceEnvironment_periodicLift_eq (L := 8) periodicHeight
    periodicHeight_oneLipschitz hp8
  obtain ⟨η, hη⟩ := exists_iceEnvironment_periodicLift_eq (L := 8) diagonalHeight
    oneLipschitz_diagonalHeight (fun x y hxy =>
      eight_dvd_diagonalHeight_sub_of_vertexMod_eq (x := x) (y := y) hxy)
  have hωh := normalizedHeight_periodicLift_eq_of_height periodicHeight_zero hω
  have hηh := normalizedHeight_periodicLift_eq_of_height diagonalHeight_zero hη
  have h8ω : HasEightPeriodGains 8 (normalizedHeight (periodicLift ω)) := by
    apply (hasEightPeriodGains_iff_same_residue ω).mpr
    intro x y hxy
    rw [hωh]
    exact hp8 x y hxy
  have h8η : HasEightPeriodGains 8 (normalizedHeight (periodicLift η)) := by
    apply (hasEightPeriodGains_iff_same_residue η).mpr
    intro x y hxy
    rw [hηh]
    exact eight_dvd_diagonalHeight_sub_of_vertexMod_eq hxy
  let a0 : E8Environment 8 × Bool := (⟨ω, h8ω⟩, false)
  let b0 : E8Environment 8 × Bool := (⟨η, h8η⟩, false)
  have ha0 : gaugeHeight a0 = periodicHeight := by
    funext x
    change normalizedHeight (periodicLift ω) x + twoGaugeOffset false = periodicHeight x
    rw [hωh]
    simp [twoGaugeOffset]
  have hb0 : gaugeHeight b0 = diagonalHeight := by
    funext x
    change normalizedHeight (periodicLift η) x + twoGaugeOffset false = diagonalHeight x
    rw [hηh]
    simp [twoGaugeOffset]
  have hs : SameEvenSpins (torusSpin a0) (torusSpin b0) := by
    intro x hx
    unfold torusSpin
    rw [ha0, hb0]
    simp only [faceSpin, if_pos hx]
    rw [evenSpin_periodicHeight_eq_diagonalHeight hx]
  have hA : evenAgreements ω = evenAgreements η := by
    calc
      evenAgreements ω = spinEvenAgreements (torusSpin a0) :=
        (OddSpinCompletion.spinEvenAgreements_torusSpin (by decide) a0).symm
      _ = spinEvenAgreements (torusSpin b0) :=
        spinEvenAgreements_eq_of_sameEvenSpins (by decide) (fun x hx => (hs x hx).symm)
      _ = evenAgreements η := OddSpinCompletion.spinEvenAgreements_torusSpin (by decide) b0
  let a : State 8 := (a0, evenAgreements ω)
  let b : State 8 := (b0, evenAgreements ω)
  have haZ : a ∈ zeroWindingEvent 8 := by
    change ZeroWinding ω
    apply (zeroWinding_iff_periodicHeight ω).mpr
    rw [hωh]
    constructor <;> norm_num [periodicHeight, triangle]
  have hbN : b ∉ zeroWindingEvent 8 := by
    intro hb
    change ZeroWinding η at hb
    have hz := (zeroWinding_iff_periodicHeight η).mp hb
    rw [hηh] at hz
    norm_num [diagonalHeight] at hz
  have hwa : stateWeight 1 a = 1 := by
    change auxiliaryWeight 1 (evenAgreements ω) (oddAgreements ω) (evenAgreements ω) = 1
    rw [auxiliaryWeight_one (evenAgreements_union_oddAgreements ω)]
    simp
  have hwb : stateWeight 1 b = 1 := by
    change auxiliaryWeight 1 (evenAgreements η) (oddAgreements η) (evenAgreements ω) = 1
    rw [hA, auxiliaryWeight_one (evenAgreements_union_oddAgreements η)]
    simp
  exact ⟨a, b, rfl, hs, haZ, hbN, hwa, hwb⟩

/-- Literal both-zero winding is not determined by the even spins together
with the induced open even edges on the actual eight-torus state space. -/
theorem zeroWindingEvent_not_determined_by_sameEvenSpins_edges :
    ¬ ∀ a b : State 8,
      SameEvenSpins (torusSpin a.1) (torusSpin b.1) → a.2 = b.2 →
      (a ∈ zeroWindingEvent 8 ↔ b ∈ zeroWindingEvent 8) := by
  obtain ⟨a, b, hAB, hs, ha, hb, _, _⟩ := exists_states_sameEvenSpins_edges_winding_collision
  intro hdet
  exact hb ((hdet a b hs hAB).mp ha)

end SquareIce.TorusLimit.DKKLMAuxiliary.WindingNonMeasurability
