import SquareIce.Components.ActualCircuitAnnulusContactAssembly

set_option warningAsError true

/-! Development candidate. Strengthen the already verified canonical
rectangle extraction to retain the actual extracted signed list and strict
interior progress. This is needed to iterate the winding argument on the
same physical circuits; an existential CrossesFrom alone loses that data.
The contact selection proof is reused from ActualCircuitRectangleExtraction. -/

open SquareIce Components
open SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

namespace SquareIce.OrderedRectangleCrossings

noncomputable section

structure CleanCrossing (h : Lattice → ℤ) (x : Lattice)
    (n : ℕ) (d : Fin 4) (sign : ℤ) (γ : List Lattice) where
  vertices : List Lattice
  first : Lattice
  last : Lattice
  length_ge : 2 ≤ vertices.length
  head_eq : vertices.head? = some first
  last_eq : vertices.getLast? = some last
  signed : SignedAgreementPath h sign vertices
  onVertices : ∀ v ∈ vertices, v ∈ γ
  start_eq : crossingProgress d (first-x) = crossingStart n d
  end_eq : crossingProgress d (last-x) = crossingStart n d+(n : ℤ)
  support : ∀ v∈vertices, integerToPlane v∈crossingRectangle x n d
  interior : ∀ k (hk : k<vertices.length), 0<k → k+1<vertices.length →
    crossingStart n d < crossingProgress d (vertices[k]'hk-x) ∧
      crossingProgress d (vertices[k]'hk-x)<crossingStart n d+(n : ℤ)

theorem CleanCrossing.toCrossesFrom
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {γ : List Lattice} (A : CleanCrossing h x n d sign γ) :
    CrossesFrom (SignedAgreementPath h) x n d sign A.first :=
  ⟨A.vertices,A.last,A.head_eq,A.last_eq,A.start_eq,A.end_eq,A.support,A.signed⟩

def CleanCrossing.changeSource {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {γ δ : List Lattice}
    (A : CleanCrossing h x n d sign γ) (hsub : ∀ v∈γ,v∈δ) :
    CleanCrossing h x n d sign δ where
  vertices := A.vertices
  first := A.first
  last := A.last
  length_ge := A.length_ge
  head_eq := A.head_eq
  last_eq := A.last_eq
  signed := A.signed
  onVertices := fun v hv => hsub v (A.onVertices v hv)
  start_eq := A.start_eq
  end_eq := A.end_eq
  support := A.support
  interior := A.interior

theorem exists_cleanCrossing_indices
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {γ : List (ℤ × ℤ)} (hp : SignedAgreementPath h sign γ)
    {s e : ℕ} (hs : s < γ.length) (he : e < γ.length) (hse : s ≤ e) (hn : 0 < n)
    (hstart : crossingProgress d (γ[s] - x) = crossingStart n d)
    (hend : crossingProgress d (γ[e] - x) = crossingStart n d + (n : ℤ))
    (horder : ∀ k (hk : k < γ.length),
      -(24 * (n : ℤ)) ≤ crossingOrder d (γ[k]'hk - x) ∧
        crossingOrder d (γ[k]'hk - x) ≤ 24 * (n : ℤ)) :
    ∃ i j (A : CleanCrossing h x n d sign γ), s ≤ i ∧ i ≤ j ∧ j ≤ e ∧
      γ[i]? = some A.first ∧ γ[j]? = some A.last ∧
      A.vertices = (γ.take (j+1)).drop i := by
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
  have hij' : i < j := by
    by_contra hnot
    have heq : i = j := by omega
    have hzw : z = w := by
      rw [heq, hjw] at hiz
      exact (Option.some.inj hiz).symm
    rw [hzw, hwend] at hzstart
    omega
  have hlen : 2 ≤ arc.length := by omega
  have hinside : ∀ k (hk : k < arc.length), 0 < k → k + 1 < arc.length →
      crossingStart n d < crossingProgress d (arc[k]'hk - x) ∧
      crossingProgress d (arc[k]'hk - x) < crossingStart n d + (n : ℤ) := by
    intro k hk hk0 hkl
    have hkv : arc[k]? = some (arc[k]'hk) := List.getElem?_eq_getElem hk
    have hkj : i+k < j := by omega
    have hbound : i+k < j+1 := by omega
    simp only [arc, List.getElem?_drop, List.getElem?_take, if_pos hbound] at hkv
    have hle := hwindow (i+k) (by omega) (by omega) _ hkv
    exact ⟨lt_of_le_of_ne hle.1 (Ne.symm (hstart_max (i+k) (by omega) (by omega) _ hkv)),
      lt_of_le_of_ne hle.2 (hend_min (i+k) (by omega) hkj _ hkv)⟩
  let A : CleanCrossing h x n d sign γ :=
    { vertices := arc
      first := z
      last := w
      length_ge := hlen
      head_eq := hhead
      last_eq := hlast
      signed := signedAgreementPath_of_isInfix hp harc
      onVertices := fun _ hv => harc.subset hv
      start_eq := hzstart
      end_eq := hwend
      support := hsupport
      interior := hinside }
  exact ⟨i,j,A,his,hij,hje,hiz,hjw,rfl⟩

/-- A pair of extreme vertices in the correct list order determines a
clean crossing, using only unit progress steps. -/
theorem exists_cleanCrossing_of_ordered_extremes
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {γ : List Lattice} (hp : SignedAgreementPath h sign γ)
    (hn : 0<n) {a b : ℕ} (ha : a<γ.length) (hb : b<γ.length) (hab : a≤b)
    (hlo : crossingProgress d (γ[a]'ha-x)≤crossingStart n d)
    (hhi : crossingStart n d+(n : ℤ)≤crossingProgress d (γ[b]'hb-x))
    (horder : ∀ v∈γ,
      -(24*(n : ℤ))≤crossingOrder d (v-x) ∧ crossingOrder d (v-x)≤24*(n : ℤ)) :
    Nonempty (CleanCrossing h x n d sign γ) := by
  obtain ⟨s,has,hsb,hs,hstart⟩ := exists_index_eq_of_isChain
    (p := fun v => crossingProgress d (v-x)) hp.2
    (fun hR => crossingProgress_step hR.1) ha hb hab
    (k := crossingStart n d) hlo (by omega)
  obtain ⟨e,hse,heb,he,hend⟩ := exists_index_eq_of_isChain
    (p := fun v => crossingProgress d (v-x)) hp.2
    (fun hR => crossingProgress_step hR.1) hs hb hsb
    (k := crossingStart n d+(n : ℤ)) (by omega) hhi
  obtain ⟨_,_,A,_,_,_,_,_,_⟩ := exists_cleanCrossing_indices hp hs he hse hn
    hstart hend (fun k hk => horder _ (List.getElem_mem hk))
  exact ⟨A⟩

/-- The physical common rectangle supplies extremes without a list order.
Reverse the list if necessary, retaining the original signed circuit. -/
theorem exists_cleanCrossing_of_extremes
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {γ : List Lattice} (hp : SignedAgreementPath h sign γ)
    (hn : 0<n)
    (hlo : ∃ a∈γ,crossingProgress d (a-x)≤crossingStart n d)
    (hhi : ∃ b∈γ,crossingStart n d+(n : ℤ)≤crossingProgress d (b-x))
    (horder : ∀ v∈γ,
      -(24*(n : ℤ))≤crossingOrder d (v-x) ∧ crossingOrder d (v-x)≤24*(n : ℤ)) :
    Nonempty (CleanCrossing h x n d sign γ) := by
  obtain ⟨u,hu,huL⟩ := hlo
  obtain ⟨v,hv,hvL⟩ := hhi
  obtain ⟨a,ha,hau⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨b,hb,hbv⟩ := List.mem_iff_getElem.mp hv
  by_cases hab : a≤b
  · exact exists_cleanCrossing_of_ordered_extremes hp hn ha hb hab
      (by simpa only [hau] using huL) (by simpa only [hbv] using hvL) horder
  · let ar := γ.length-1-a
    let br := γ.length-1-b
    have har : ar<γ.reverse.length := by
      simp only [ar,List.length_reverse]; omega
    have hbr : br<γ.reverse.length := by
      simp only [br,List.length_reverse]; omega
    have hle : ar≤br := by simp only [ar,br]; omega
    have harval : γ.length-1-ar=a := by simp only [ar]; omega
    have hbrval : γ.length-1-br=b := by simp only [br]; omega
    have hlu : crossingProgress d (γ.reverse[ar]'har-x)≤crossingStart n d := by
      rw [List.getElem_reverse har]
      simpa only [harval,hau] using huL
    have hlv : crossingStart n d+(n : ℤ)≤crossingProgress d (γ.reverse[br]'hbr-x) := by
      rw [List.getElem_reverse hbr]
      simpa only [hbrval,hbv] using hvL
    obtain ⟨A⟩ := exists_cleanCrossing_of_ordered_extremes
      (signedAgreementPath_reverse hp) hn har hbr hle hlu hlv
      (fun z hz => horder z (List.mem_reverse.mp hz))
    exact ⟨A.changeSource (fun z hz => List.mem_reverse.mp hz)⟩

/-- If the input has no later start contact up to a supplied end,
the canonical clean crossing retains the supplied first contact. -/
theorem exists_cleanCrossing_at_start
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {γ : List Lattice} (hp : SignedAgreementPath h sign γ)
    (hn : 0<n) {s e : ℕ} (hs : s<γ.length) (he : e<γ.length) (hse : s≤e)
    (hstart : crossingProgress d (γ[s]'hs-x)=crossingStart n d)
    (hend : crossingProgress d (γ[e]'he-x)=crossingStart n d+(n : ℤ))
    (hclean : ∀ k (hk : k<γ.length), s<k → k≤e →
      crossingProgress d (γ[k]'hk-x)≠crossingStart n d)
    (horder : ∀ v∈γ,
      -(24*(n : ℤ))≤crossingOrder d (v-x) ∧ crossingOrder d (v-x)≤24*(n : ℤ)) :
    ∃ A : CleanCrossing h x n d sign γ,A.first=γ[s]'hs := by
  obtain ⟨i,j,A,hsi,hij,hje,hif,hjl,hA⟩ :=
    exists_cleanCrossing_indices hp hs he hse hn hstart hend
      (fun k hk => horder _ (List.getElem_mem hk))
  have hilen : i<γ.length := by omega
  have hfirst : γ[i]'hilen=A.first := by
    rw [List.getElem?_eq_getElem hilen] at hif
    exact Option.some.inj hif
  have his : i=s := by
    by_contra hne
    have hh := hclean i hilen (by omega) (by omega)
    rw [hfirst,A.start_eq] at hh
    exact hh rfl
  subst i
  exact ⟨A,hfirst.symm⟩

end
end SquareIce.OrderedRectangleCrossings
