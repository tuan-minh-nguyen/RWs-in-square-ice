import SquareIce.Components.Crossings.ActualCircuitRectangleArcs

/-!
# Canonical rectangle arcs cut from actual signed-agreement paths

A start contact followed by an end contact determines a canonical rectangle
arc: take the first end contact after the start and the last start contact
before that end.  Unit progress steps force every progress coordinate between
these contacts into the required closed interval.  Transverse containment is
kept as an explicit geometric premise.  No arc is assumed as an input.
-/

namespace SquareIce.OrderedRectangleCrossings

open Components

/-- Discrete intermediate value for a sequence whose steps are `±1`. -/
theorem exists_index_eq_of_unitSteps (f : ℕ → ℤ) {a b : ℕ} {k : ℤ}
    (hstep : ∀ i, a ≤ i → i < b →
      f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1)
    (hab : a ≤ b) (ha : f a ≤ k) (hb : k ≤ f b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ f c = k := by
  suffices H : ∀ d a b, b - a = d →
      (∀ i, a ≤ i → i < b → f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1) →
      a ≤ b → f a ≤ k → k ≤ f b → ∃ c, a ≤ c ∧ c ≤ b ∧ f c = k by
    exact H (b - a) a b rfl hstep hab ha hb
  intro d
  induction d with
  | zero =>
      intro a b hd _ hab ha hb
      have hab' : a = b := by omega
      subst b
      exact ⟨a, le_rfl, le_rfl, le_antisymm ha hb⟩
  | succ d ih =>
      intro a b hd hstep hab ha hb
      by_cases hak : f a = k
      · exact ⟨a, le_rfl, hab, hak⟩
      have ha' : f a < k := by omega
      have hab' : a < b := by
        by_contra h
        have hab'' : a = b := by omega
        subst b
        omega
      by_cases hnext : f (a + 1) = k
      · exact ⟨a + 1, by omega, hab', hnext⟩
      have hnextlt : f (a + 1) < k := by
        rcases hstep a le_rfl hab' with hs | hs <;> omega
      obtain ⟨c, hac, hcb, hc⟩ := ih (a + 1) b (by omega)
        (fun i hai hib => hstep i (by omega) hib) (by omega) (by omega) hb
      exact ⟨c, by omega, hcb, hc⟩

/-- Discrete intermediate value along an indexed list chain. -/
theorem exists_index_eq_of_isChain {α : Type*} {R : α → α → Prop}
    {p : α → ℤ} {γ : List α} (hchain : γ.IsChain R)
    (hunit : ∀ {u v}, R u v → p v = p u + 1 ∨ p v = p u - 1)
    {a b : ℕ} (ha : a < γ.length) (hb : b < γ.length) (hab : a ≤ b)
    {k : ℤ} (hak : p γ[a] ≤ k) (hkb : k ≤ p γ[b]) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ ∃ (hc : c < γ.length), p (γ[c]'hc) = k := by
  let f : ℕ → ℤ := fun q => if hq : q < γ.length then p γ[q] else 0
  have hf (q : ℕ) (hq : q < γ.length) : f q = p γ[q] := by
    simp [f, hq]
  have hstep : ∀ q, a ≤ q → q < b →
      f (q + 1) = f q + 1 ∨ f (q + 1) = f q - 1 := by
    intro q _ hq
    have hq1 : q + 1 < γ.length := by omega
    have hq0 : q < γ.length := by omega
    rw [hf (q + 1) hq1, hf q hq0]
    exact hunit (List.isChain_iff_getElem.mp hchain q hq1)
  have hfa : f a ≤ k := by rw [hf a ha]; exact hak
  have hfb : k ≤ f b := by rw [hf b hb]; exact hkb
  obtain ⟨c, hac, hcb, hc⟩ := exists_index_eq_of_unitSteps f hstep hab hfa hfb
  have hclen : c < γ.length := by omega
  exact ⟨c, hac, hcb, hclen, by rwa [← hf c hclen]⟩

/-- Progress changes by exactly one across an actual diagonal edge, in all
four rectangle directions (including the two with negated progress). -/
theorem crossingProgress_step {x u v : ℤ × ℤ} {d : Fin 4}
    (huv : DiagonalAdjacent u v) :
    crossingProgress d (v - x) = crossingProgress d (u - x) + 1 ∨
      crossingProgress d (v - x) = crossingProgress d (u - x) - 1 := by
  fin_cases d <;>
    rcases huv with h | h | h | h <;> subst v <;>
    simp [crossingProgress] <;> omega

/-- Select the first end contact after `s`, then the last start contact before
it.  The transverse bound is required only on the input vertices; the progress
bound on the selected infix is proved from the two contact choices. -/
theorem exists_crossingArc_of_signedAgreementPath_indices
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {γ : List (ℤ × ℤ)} (hp : SignedAgreementPath h sign γ)
    {s e : ℕ} (hs : s < γ.length) (he : e < γ.length) (hse : s ≤ e)
    (hstart : crossingProgress d (γ[s] - x) = crossingStart n d)
    (hend : crossingProgress d (γ[e] - x) = crossingStart n d + (n : ℤ))
    (horder : ∀ k (hk : k < γ.length),
      -(24 * (n : ℤ)) ≤ crossingOrder d (γ[k]'hk - x) ∧
        crossingOrder d (γ[k]'hk - x) ≤ 24 * (n : ℤ)) :
    ∃ i j z w arc, s ≤ i ∧ i ≤ j ∧ j ≤ e ∧ j < γ.length ∧
      γ[i]? = some z ∧ γ[j]? = some w ∧
      arc = (γ.take (j + 1)).drop i ∧
      crossingProgress d (z - x) = crossingStart n d ∧
      crossingProgress d (w - x) = crossingStart n d + (n : ℤ) ∧
      (∀ k, i < k → k ≤ j → ∀ v, γ[k]? = some v →
        crossingProgress d (v - x) ≠ crossingStart n d) ∧
      (∀ k, s ≤ k → k < j → ∀ v, γ[k]? = some v →
        crossingProgress d (v - x) ≠ crossingStart n d + (n : ℤ)) ∧
      (arc <:+: γ) ∧ arc.head? = some z ∧ arc.getLast? = some w ∧
      ∀ v ∈ arc, Components.integerToPlane v ∈ crossingRectangle x n d := by
  classical
  have hlevels : crossingStart n d ≤ crossingStart n d + (n : ℤ) := by omega
  let J : ℕ → Prop := fun k => ∃ v, γ[k]? = some v ∧ s ≤ k ∧
    crossingProgress d (v - x) = crossingStart n d + (n : ℤ)
  have hJe : J e := ⟨γ[e], List.getElem?_eq_getElem he, hse, hend⟩
  have hJ : ∃ k, J k := ⟨e, hJe⟩
  let j := Nat.find hJ
  have hjJ : J j := Nat.find_spec hJ
  obtain ⟨w, hjw, hjs, hwend⟩ := hjJ
  have hjlen : j < γ.length := by
    rcases List.getElem?_eq_some_iff.mp hjw with ⟨hk, _⟩
    exact hk
  have hjget : γ[j]'hjlen = w := by
    rcases List.getElem?_eq_some_iff.mp hjw with ⟨hk, hkget⟩
    simpa only using hkget
  have hje : j ≤ e := by
    by_contra h
    exact Nat.find_min hJ (by omega) hJe
  let I : ℕ → Prop := fun k => ∃ v, γ[k]? = some v ∧
    crossingProgress d (v - x) = crossingStart n d
  have hIs : I s := ⟨γ[s], List.getElem?_eq_getElem hs, hstart⟩
  let i := Nat.findGreatest I j
  have hiI : I i := Nat.findGreatest_spec hjs hIs
  obtain ⟨z, hiz, hzstart⟩ := hiI
  have hij : i ≤ j := Nat.findGreatest_le j
  have his : s ≤ i := Nat.le_findGreatest hjs hIs
  have hilen : i < γ.length := by omega
  have higet : γ[i]'hilen = z := by
    rcases List.getElem?_eq_some_iff.mp hiz with ⟨hk, hkget⟩
    simpa only using hkget
  have hstart_max : ∀ k, i < k → k ≤ j → ∀ v, γ[k]? = some v →
      crossingProgress d (v - x) ≠ crossingStart n d := by
    intro k hik hkj v hkv hv
    exact Nat.findGreatest_is_greatest (P := I) hik hkj ⟨v, hkv, hv⟩
  have hend_min : ∀ k, s ≤ k → k < j → ∀ v, γ[k]? = some v →
      crossingProgress d (v - x) ≠ crossingStart n d + (n : ℤ) := by
    intro k hsk hkj v hkv hv
    exact Nat.find_min hJ hkj ⟨v, hkv, hsk, hv⟩
  have hwindow : ∀ k, i ≤ k → k ≤ j → ∀ v, γ[k]? = some v →
      crossingStart n d ≤ crossingProgress d (v - x) ∧
        crossingProgress d (v - x) ≤ crossingStart n d + (n : ℤ) := by
    intro k hik hkj v hkv
    by_cases hki : k = i
    · subst k
      rw [hiz] at hkv
      cases hkv
      rw [hzstart]
      exact ⟨le_rfl, hlevels⟩
    by_cases hke : k = j
    · subst k
      rw [hjw] at hkv
      cases hkv
      rw [hwend]
      exact ⟨hlevels, le_rfl⟩
    have hik' : i < k := by omega
    have hkj' : k < j := by omega
    have hklen : k < γ.length := by omega
    have hkget : γ[k]'hklen = v := by
      rcases List.getElem?_eq_some_iff.mp hkv with ⟨hk, hkget'⟩
      simpa only using hkget'
    constructor
    · by_contra hbelow
      obtain ⟨l, hkl, hlj, hllen, hlval⟩ := exists_index_eq_of_isChain
        (p := fun v => crossingProgress d (v - x)) hp.2
        (fun hR => crossingProgress_step hR.1) hklen hjlen (by omega)
        (k := crossingStart n d) (by rw [hkget]; omega) (by rw [hjget]; omega)
      exact hstart_max l (by omega) hlj γ[l]
        (List.getElem?_eq_getElem hllen) hlval
    · by_contra habove
      obtain ⟨l, hil, hlk, hllen, hlval⟩ := exists_index_eq_of_isChain
        (p := fun v => crossingProgress d (v - x)) hp.2
        (fun hR => crossingProgress_step hR.1) hilen hklen (by omega)
        (k := crossingStart n d + (n : ℤ))
        (by rw [higet, hzstart]; omega) (by rw [hkget]; omega)
      exact hend_min l (by omega) (by omega) γ[l]
        (List.getElem?_eq_getElem hllen) hlval
  let arc := (γ.take (j + 1)).drop i
  have harc : arc <:+: γ :=
    (List.drop_suffix i (γ.take (j + 1))).isInfix.trans
      (List.take_prefix (j + 1) γ).isInfix
  have hhead : arc.head? = some z := by
    rw [List.head?_eq_getElem?]
    simp [arc, List.getElem?_drop, hiz, show i < j + 1 by omega]
  have harclen : arc.length = j + 1 - i := by
    simp [arc, List.length_drop, List.length_take,
      Nat.min_eq_left (show j + 1 ≤ γ.length by omega)]
  have hlastidx : i + (arc.length - 1) = j := by
    rw [harclen]
    omega
  have hlast : arc.getLast? = some w := by
    rw [List.getLast?_eq_getElem?, List.getElem?_drop]
    rw [hlastidx, List.getElem?_take, if_pos (by omega), hjw]
  have hsupport : ∀ v ∈ arc,
      Components.integerToPlane v ∈ crossingRectangle x n d := by
    intro v hv
    rw [List.mem_iff_getElem?] at hv
    obtain ⟨q, hq⟩ := hv
    simp only [arc, List.getElem?_drop, List.getElem?_take] at hq
    by_cases hqbound : i + q < j + 1
    · rw [if_pos hqbound] at hq
      have hklen : i + q < γ.length := by
        rcases List.getElem?_eq_some_iff.mp hq with ⟨hk, _⟩
        exact hk
      have hkget : γ[i + q]'hklen = v := by
        rcases List.getElem?_eq_some_iff.mp hq with ⟨hk, hkget'⟩
        simpa only using hkget'
      have hpwin := hwindow (i + q) (by omega) (by omega) v hq
      rw [mem_crossingRectangle_iff]
      refine ⟨hpwin, ?_⟩
      simpa only [hkget] using horder (i + q) hklen
    · rw [if_neg hqbound] at hq
      contradiction
  exact ⟨i, j, z, w, arc, his, hij, hje, hjlen, hiz, hjw, rfl,
    hzstart, hwend, hstart_max, hend_min, harc, hhead, hlast, hsupport⟩

/-- The selected arc is a crossing from the last start contact. -/
theorem exists_crossesFrom_of_signedAgreementPath_indices
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {γ : List (ℤ × ℤ)} (hp : SignedAgreementPath h sign γ)
    {s e : ℕ} (hs : s < γ.length) (he : e < γ.length) (hse : s ≤ e)
    (hstart : crossingProgress d (γ[s] - x) = crossingStart n d)
    (hend : crossingProgress d (γ[e] - x) = crossingStart n d + (n : ℤ))
    (horder : ∀ k (hk : k < γ.length),
      -(24 * (n : ℤ)) ≤ crossingOrder d (γ[k]'hk - x) ∧
        crossingOrder d (γ[k]'hk - x) ≤ 24 * (n : ℤ)) :
    ∃ i j z w arc, s ≤ i ∧ i ≤ j ∧ j ≤ e ∧ j < γ.length ∧
      γ[i]? = some z ∧ γ[j]? = some w ∧
      arc = (γ.take (j + 1)).drop i ∧
      crossingProgress d (z - x) = crossingStart n d ∧
      crossingProgress d (w - x) = crossingStart n d + (n : ℤ) ∧
      (∀ k, i < k → k ≤ j → ∀ v, γ[k]? = some v →
        crossingProgress d (v - x) ≠ crossingStart n d) ∧
      (∀ k, s ≤ k → k < j → ∀ v, γ[k]? = some v →
        crossingProgress d (v - x) ≠ crossingStart n d + (n : ℤ)) ∧
      CrossesFrom (SignedAgreementPath h) x n d sign z := by
  obtain ⟨i, j, z, w, arc, his, hij, hje, hjlen, hiz, hjw, heq,
      hzstart, hwend, hstart_max, hend_min, harc, hhead, hlast, hsupport⟩ :=
    exists_crossingArc_of_signedAgreementPath_indices hp hs he hse hstart hend horder
  exact ⟨i, j, z, w, arc, his, hij, hje, hjlen, hiz, hjw, heq,
    hzstart, hwend, hstart_max, hend_min,
    crossesFrom_of_signedAgreementPath_infix hp harc hhead hlast hzstart hwend hsupport⟩

/-- Circuit specialization of canonical rectangle extraction. -/
theorem exists_crossesFrom_of_signedAgreementCircuit_indices
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {γ : List (ℤ × ℤ)} (hp : SignedAgreementCircuit h sign γ)
    {s e : ℕ} (hs : s < γ.length) (he : e < γ.length) (hse : s ≤ e)
    (hstart : crossingProgress d (γ[s] - x) = crossingStart n d)
    (hend : crossingProgress d (γ[e] - x) = crossingStart n d + (n : ℤ))
    (horder : ∀ k (hk : k < γ.length),
      -(24 * (n : ℤ)) ≤ crossingOrder d (γ[k]'hk - x) ∧
        crossingOrder d (γ[k]'hk - x) ≤ 24 * (n : ℤ)) :
    ∃ i j z w arc, s ≤ i ∧ i ≤ j ∧ j ≤ e ∧ j < γ.length ∧
      γ[i]? = some z ∧ γ[j]? = some w ∧
      arc = (γ.take (j + 1)).drop i ∧
      crossingProgress d (z - x) = crossingStart n d ∧
      crossingProgress d (w - x) = crossingStart n d + (n : ℤ) ∧
      (∀ k, i < k → k ≤ j → ∀ v, γ[k]? = some v →
        crossingProgress d (v - x) ≠ crossingStart n d) ∧
      (∀ k, s ≤ k → k < j → ∀ v, γ[k]? = some v →
        crossingProgress d (v - x) ≠ crossingStart n d + (n : ℤ)) ∧
      CrossesFrom (SignedAgreementPath h) x n d sign z :=
  exists_crossesFrom_of_signedAgreementPath_indices hp.path hs he hse
    hstart hend horder

/-- **Exit-before-entry orientation.**  If an end contact occurs before a
start contact, reverse the actual path and apply canonical forward extraction.
The output therefore has the required start-to-end orientation, not the
reversed rectangle endpoints. -/
theorem exists_crossesFrom_of_signedAgreementPath_reverse_indices
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {γ : List (ℤ × ℤ)} (hp : SignedAgreementPath h sign γ)
    {s e : ℕ} (hs : s < γ.length) (he : e < γ.length) (hes : e ≤ s)
    (hstart : crossingProgress d (γ[s] - x) = crossingStart n d)
    (hend : crossingProgress d (γ[e] - x) = crossingStart n d + (n : ℤ))
    (horder : ∀ k (hk : k < γ.length),
      -(24 * (n : ℤ)) ≤ crossingOrder d (γ[k]'hk - x) ∧
        crossingOrder d (γ[k]'hk - x) ≤ 24 * (n : ℤ)) :
    ∃ z, CrossesFrom (SignedAgreementPath h) x n d sign z := by
  let rs := γ.length - 1 - s
  let re := γ.length - 1 - e
  have hrs : rs < γ.reverse.length := by
    simp only [List.length_reverse, rs]
    omega
  have hre : re < γ.reverse.length := by
    simp only [List.length_reverse, re]
    omega
  have hrsRe : rs ≤ re := by
    simp only [re, rs]
    omega
  have hrsVal : γ.length - 1 - rs = s := by
    simp only [rs]
    omega
  have hreVal : γ.length - 1 - re = e := by
    simp only [re]
    omega
  have hstartR : crossingProgress d (γ.reverse[rs]'hrs - x) = crossingStart n d := by
    rw [List.getElem_reverse hrs]
    simpa only [hrsVal] using hstart
  have hendR : crossingProgress d (γ.reverse[re]'hre - x) =
      crossingStart n d + (n : ℤ) := by
    rw [List.getElem_reverse hre]
    simpa only [hreVal] using hend
  have horderR : ∀ k (hk : k < γ.reverse.length),
      -(24 * (n : ℤ)) ≤ crossingOrder d (γ.reverse[k]'hk - x) ∧
        crossingOrder d (γ.reverse[k]'hk - x) ≤ 24 * (n : ℤ) := by
    intro k hk
    have hk' : k < γ.length := by simpa only [List.length_reverse] using hk
    have hkorig : γ.length - 1 - k < γ.length := by omega
    rw [List.getElem_reverse hk]
    simpa only using horder (γ.length - 1 - k) hkorig
  obtain ⟨i, j, z, w, arc, _, _, _, _, _, _, _, _, _, _, _, hcross⟩ :=
    exists_crossesFrom_of_signedAgreementPath_indices
      (signedAgreementPath_reverse hp)
      hrs hre hrsRe hstartR hendR horderR
  exact ⟨z, hcross⟩

/-- Circuit specialization for the exit-before-entry orientation. -/
theorem exists_crossesFrom_of_signedAgreementCircuit_reverse_indices
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {γ : List (ℤ × ℤ)} (hp : SignedAgreementCircuit h sign γ)
    {s e : ℕ} (hs : s < γ.length) (he : e < γ.length) (hes : e ≤ s)
    (hstart : crossingProgress d (γ[s] - x) = crossingStart n d)
    (hend : crossingProgress d (γ[e] - x) = crossingStart n d + (n : ℤ))
    (horder : ∀ k (hk : k < γ.length),
      -(24 * (n : ℤ)) ≤ crossingOrder d (γ[k]'hk - x) ∧
        crossingOrder d (γ[k]'hk - x) ≤ 24 * (n : ℤ)) :
    ∃ z, CrossesFrom (SignedAgreementPath h) x n d sign z :=
  exists_crossesFrom_of_signedAgreementPath_reverse_indices hp.path hs he hes
    hstart hend horder

end SquareIce.OrderedRectangleCrossings
