import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import SquareIce.RaySpinka.Finite.GeneralHeight

namespace SquareIce.RaySpinkaGeneralHeight

open SimpleGraph

private theorem colorIncrement_swap_bridge {a b : ZMod 3} (hab : a ≠ b) :
    colorIncrement b a = -colorIncrement a b := by
  revert a b
  decide

private theorem walkIntegral_map_bridge {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (δ : W → W → ℤ)
    {u v : V} (p : G.Walk u v) :
    walkIntegral δ (p.map f) = walkIntegral (fun x y => δ (f x) (f y)) p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [SimpleGraph.Walk.map_cons, walkIntegral, ih]

end SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.RaySpinkaGeneralHeight

open SimpleGraph
open scoped BigOperators

/-- Value of the `+` directed edge or its reverse, carried by a dart. -/
private def horizontalTerm (d : latticeGraph.Dart) (z : ℤ × ℤ) : ℤ :=
  if d.snd = east d.fst then
    (if d.fst = z then 1 else 0)
  else if d.fst = east d.snd then
    (if d.snd = z then -1 else 0)
  else 0

private def verticalTerm (d : latticeGraph.Dart) (z : ℤ × ℤ) : ℤ :=
  if d.snd = north d.fst then
    (if d.fst = z then 1 else 0)
  else if d.fst = north d.snd then
    (if d.snd = z then -1 else 0)
  else 0

/-- The signed multiplicities of horizontal edges in a walk. -/
private def horizontalChain {u v : ℤ × ℤ} (p : latticeGraph.Walk u v) (z : ℤ × ℤ) : ℤ :=
  (p.darts.map fun d => horizontalTerm d z).sum

/-- The signed multiplicities of vertical edges in a walk. -/
private def verticalChain {u v : ℤ × ℤ} (p : latticeGraph.Walk u v) (z : ℤ × ℤ) : ℤ :=
  (p.darts.map fun d => verticalTerm d z).sum

private lemma horizontalChain_eq_zero_of_fst {u v : ℤ × ℤ} (p : latticeGraph.Walk u v)
    {z : ℤ × ℤ} (hz : z ∉ p.support) : horizontalChain p z = 0 := by
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  have hfst := p.dart_fst_mem_support_of_mem_darts hd
  have hsnd := p.dart_snd_mem_support_of_mem_darts hd
  by_cases he : d.snd = east d.fst
  · by_cases hdz : d.fst = z
    · subst z
      exact (hz hfst).elim
    · rw [horizontalTerm, if_pos he, if_neg hdz]
  · by_cases hw : d.fst = east d.snd
    · by_cases hwz : d.snd = z
      · subst z
        exact (hz hsnd).elim
      · rw [horizontalTerm, if_neg he, if_pos hw, if_neg hwz]
    · rw [horizontalTerm, if_neg he, if_neg hw]

private lemma horizontalChain_eq_zero_of_snd {u v : ℤ × ℤ} (p : latticeGraph.Walk u v)
    {z : ℤ × ℤ} (hz : east z ∉ p.support) : horizontalChain p z = 0 := by
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  have hfst := p.dart_fst_mem_support_of_mem_darts hd
  have hsnd := p.dart_snd_mem_support_of_mem_darts hd
  by_cases he : d.snd = east d.fst
  · by_cases hdz : d.fst = z
    · subst z
      exfalso
      apply hz
      rwa [← he]
    · rw [horizontalTerm, if_pos he, if_neg hdz]
  · by_cases hw : d.fst = east d.snd
    · by_cases hwz : d.snd = z
      · subst z
        exfalso
        apply hz
        rwa [← hw]
      · rw [horizontalTerm, if_neg he, if_pos hw, if_neg hwz]
    · rw [horizontalTerm, if_neg he, if_neg hw]

private lemma verticalChain_eq_zero_of_fst {u v : ℤ × ℤ} (p : latticeGraph.Walk u v)
    {z : ℤ × ℤ} (hz : z ∉ p.support) : verticalChain p z = 0 := by
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  have hfst := p.dart_fst_mem_support_of_mem_darts hd
  have hsnd := p.dart_snd_mem_support_of_mem_darts hd
  by_cases he : d.snd = north d.fst
  · by_cases hdz : d.fst = z
    · subst z
      exact (hz hfst).elim
    · rw [verticalTerm, if_pos he, if_neg hdz]
  · by_cases hw : d.fst = north d.snd
    · by_cases hwz : d.snd = z
      · subst z
        exact (hz hsnd).elim
      · rw [verticalTerm, if_neg he, if_pos hw, if_neg hwz]
    · rw [verticalTerm, if_neg he, if_neg hw]

private lemma verticalChain_eq_zero_of_snd {u v : ℤ × ℤ} (p : latticeGraph.Walk u v)
    {z : ℤ × ℤ} (hz : north z ∉ p.support) : verticalChain p z = 0 := by
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  have hfst := p.dart_fst_mem_support_of_mem_darts hd
  have hsnd := p.dart_snd_mem_support_of_mem_darts hd
  by_cases he : d.snd = north d.fst
  · by_cases hdz : d.fst = z
    · subst z
      exfalso
      apply hz
      rwa [← he]
    · rw [verticalTerm, if_pos he, if_neg hdz]
  · by_cases hw : d.fst = north d.snd
    · by_cases hwz : d.snd = z
      · subst z
        exfalso
        apply hz
        rwa [← hw]
      · rw [verticalTerm, if_neg he, if_pos hw, if_neg hwz]
    · rw [verticalTerm, if_neg he, if_neg hw]

private lemma horizontalChain_finiteSupport {u v : ℤ × ℤ} (p : latticeGraph.Walk u v) :
    Function.HasFiniteSupport (horizontalChain p) := by
  apply Set.Finite.subset p.support.finite_toSet
  intro z hz
  by_contra hzp
  exact hz (horizontalChain_eq_zero_of_fst p hzp)

private lemma verticalChain_finiteSupport {u v : ℤ × ℤ} (p : latticeGraph.Walk u v) :
    Function.HasFiniteSupport (verticalChain p) := by
  apply Set.Finite.subset p.support.finite_toSet
  intro z hz
  by_contra hzp
  exact hz (verticalChain_eq_zero_of_fst p hzp)


/-- Prefix sum through height `y` of a finitely supported vertical column. -/
private noncomputable def columnPrefix (h : ℤ → ℤ) (y : ℤ) : ℤ :=
  ∑ᶠ t, if t ≤ y then h t else 0

private lemma columnPrefix_finiteSupport_term (h : ℤ → ℤ)
    (hh : Function.HasFiniteSupport h) (y : ℤ) :
    Function.HasFiniteSupport (fun t => if t ≤ y then h t else 0) := by
  apply Set.Finite.subset hh
  intro t ht
  apply Function.mem_support.mpr
  intro hzero
  apply Function.mem_support.mp ht
  simp [hzero]

private lemma columnPrefix_eq_zero_of_forall (h : ℤ → ℤ) {y : ℤ}
    (hy : ∀ t, t ≤ y → h t = 0) : columnPrefix h y = 0 := by
  unfold columnPrefix
  rw [← finsum_zero]
  apply finsum_congr
  intro t
  by_cases ht : t ≤ y
  · simp [ht, hy t ht]
  · simp [ht]

private lemma columnPrefix_eq_total_of_forall (h : ℤ → ℤ) {y : ℤ}
    (hy : ∀ t, y < t → h t = 0) : columnPrefix h y = ∑ᶠ t, h t := by
  unfold columnPrefix
  apply finsum_congr
  intro t
  by_cases ht : t ≤ y
  · simp [ht]
  · have hyt : y < t := lt_of_not_ge ht
    simp [ht, hy t hyt]

private lemma columnPrefix_succ (h : ℤ → ℤ) (hh : Function.HasFiniteSupport h) (y : ℤ) :
    columnPrefix h (y + 1) = columnPrefix h y + h (y + 1) := by
  have hsplit : ∀ t : ℤ, (if t ≤ y + 1 then h t else 0) =
      (if t ≤ y then h t else 0) + (if t = y + 1 then h t else 0) := by
    intro t
    split_ifs <;> omega
  have hsingle : Function.HasFiniteSupport (fun t : ℤ => if t = y + 1 then h t else 0) := by
    apply Set.Finite.subset (Set.finite_singleton (y + 1))
    intro t ht
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    exact Function.mem_support.mp ht (if_neg hne)
  unfold columnPrefix
  rw [finsum_congr hsplit, finsum_add_distrib
    (columnPrefix_finiteSupport_term h hh y) hsingle]
  have hs : (∑ᶠ t : ℤ, if t = y + 1 then h t else 0) = h (y + 1) := by
    calc
      _ = (if y + 1 = y + 1 then h (y + 1) else 0) := by
        apply finsum_eq_single
        intro t ht
        exact if_neg ht
      _ = _ := if_pos rfl
  rw [hs]

private noncomputable def faceChain (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) : ℤ :=
  columnPrefix (fun y => h (z.1, y)) z.2

private lemma faceChain_eq_zero_of_column {h : ℤ × ℤ → ℤ} {x : ℤ}
    (hx : ∀ y, h (x, y) = 0) (y : ℤ) : faceChain h (x, y) = 0 := by
  apply columnPrefix_eq_zero_of_forall
  intro t _
  exact hx t

/-- The canonical face coefficients have finite support.  The zero-total
condition rules out a nonzero constant tail above each column. -/
private lemma faceChain_finiteSupport {h : ℤ × ℤ → ℤ}
    (hh : Function.HasFiniteSupport h)
    (htotal : ∀ x, ∑ᶠ y, h (x, y) = 0) :
    Function.HasFiniteSupport (faceChain h) := by
  obtain ⟨a, ha⟩ := (hh.image Prod.snd).bddBelow
  obtain ⟨b, hb⟩ := (hh.image Prod.snd).bddAbove
  apply Set.Finite.subset ((hh.image Prod.fst).prod (Set.finite_Icc a b))
  rintro ⟨x, y⟩ hz
  have hzne : faceChain h (x, y) ≠ 0 := hz
  have hx : x ∈ Prod.fst '' Function.support h := by
    by_contra hx'
    apply hzne
    apply faceChain_eq_zero_of_column
    intro t
    by_contra hne
    exact hx' ⟨(x, t), hne, rfl⟩
  have hay : a ≤ y := by
    by_contra hay'
    have hya : y < a := lt_of_not_ge hay'
    apply hzne
    apply columnPrefix_eq_zero_of_forall
    intro t hty
    by_contra hne
    have hat : a ≤ t := ha ⟨(x, t), hne, rfl⟩
    omega
  have hyb : y ≤ b := by
    by_contra hyb'
    have hby : b < y := lt_of_not_ge hyb'
    apply hzne
    change columnPrefix (fun y => h (x, y)) y = 0
    have hz : ∀ t, y < t → h (x, t) = 0 := by
      intro t hty
      by_contra hne
      have htb : t ≤ b := hb ⟨(x, t), hne, rfl⟩
      omega
    rw [columnPrefix_eq_total_of_forall _ hz]
    exact htotal x
  exact ⟨hx, hay, hyb⟩

private lemma faceChain_horizontal {h : ℤ × ℤ → ℤ}
    (hh : Function.HasFiniteSupport h) (x y : ℤ) :
    faceChain h (x, y + 1) = faceChain h (x, y) + h (x, y + 1) := by
  have hcol : Function.HasFiniteSupport (fun y => h (x, y)) := by
    change (Function.support (fun y => h (x, y))).Finite
    change ((fun y : ℤ => (x, y)) ⁻¹' Function.support h).Finite
    exact Set.Finite.preimage (fun a _ b _ hab => congrArg Prod.snd hab) hh
  exact columnPrefix_succ _ hcol y


private lemma chain_divergence_term (d : latticeGraph.Dart) (q : ℤ × ℤ) :
    horizontalTerm d (q.1 - 1, q.2) - horizontalTerm d q +
      verticalTerm d (q.1, q.2 - 1) - verticalTerm d q =
      (if d.snd = q then 1 else 0) - (if d.fst = q then 1 else 0) := by
  rcases d with ⟨⟨a, b⟩, hd⟩
  change ColoringAdjacent a b at hd
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bX, bY⟩
  rcases q with ⟨qx, qy⟩
  simp only at hd ⊢
  rcases hd with h | h | h | h
  · simp only [east, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [horizontalTerm, verticalTerm, east, north, Prod.ext_iff]
    split_ifs <;> omega
  · simp only [east, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [horizontalTerm, verticalTerm, east, north, Prod.ext_iff]
    split_ifs <;> omega
  · simp only [north, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [horizontalTerm, verticalTerm, east, north, Prod.ext_iff]
    split_ifs <;> omega
  · simp only [north, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [horizontalTerm, verticalTerm, east, north, Prod.ext_iff]
    split_ifs <;> omega


private lemma chain_divergence {u : ℤ × ℤ} (p : latticeGraph.Walk u u) (q : ℤ × ℤ) :
    horizontalChain p (q.1 - 1, q.2) - horizontalChain p q +
      verticalChain p (q.1, q.2 - 1) - verticalChain p q = 0 := by
  have hdiv : horizontalChain p (q.1 - 1, q.2) - horizontalChain p q +
      verticalChain p (q.1, q.2 - 1) - verticalChain p q =
      (p.darts.map fun d => (if d.snd = q then 1 else 0) -
        (if d.fst = q then 1 else 0)).sum := by
    unfold horizontalChain verticalChain
    induction p.darts with
    | nil => simp
    | cons d l ih =>
        simp only [List.map_cons, List.sum_cons]
        have hd := chain_divergence_term d q
        linear_combination hd + ih
  have hlists : u :: p.darts.map (·.snd) = p.darts.map (·.fst) ++ [u] := by
    rw [p.cons_map_snd_darts, p.map_fst_darts_append]
  have hend : (p.darts.map fun d => (if d.snd = q then (1 : ℤ) else 0)).sum =
      (p.darts.map fun d => (if d.fst = q then (1 : ℤ) else 0)).sum := by
    have hh := congrArg (fun l : List (ℤ × ℤ) =>
      (l.map fun z => if z = q then (1 : ℤ) else 0).sum) hlists
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.map_map] at hh
    change (if u = q then (1 : ℤ) else 0) +
      (p.darts.map fun d => if d.snd = q then 1 else 0).sum =
      (p.darts.map fun d => if d.fst = q then 1 else 0).sum +
      ((if u = q then 1 else 0) + 0) at hh
    linarith
  rw [hdiv]
  have hsplit : (p.darts.map fun d => (if d.snd = q then (1 : ℤ) else 0) -
      (if d.fst = q then 1 else 0)).sum =
      (p.darts.map fun d => (if d.snd = q then (1 : ℤ) else 0)).sum -
      (p.darts.map fun d => (if d.fst = q then (1 : ℤ) else 0)).sum := by
    induction p.darts with
    | nil => simp
    | cons d l ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        ring
  rw [hsplit, hend, sub_self]

private lemma column_finiteSupport {h : ℤ × ℤ → ℤ}
    (hh : Function.HasFiniteSupport h) (x : ℤ) :
    Function.HasFiniteSupport (fun y => h (x, y)) := by
  change ((fun y : ℤ => (x, y)) ⁻¹' Function.support h).Finite
  exact Set.Finite.preimage (fun a _ b _ hab => congrArg Prod.snd hab) hh

private lemma columnTotal_pred {u : ℤ × ℤ} (p : latticeGraph.Walk u u) (x : ℤ) :
    (∑ᶠ y, horizontalChain p (x - 1, y)) = ∑ᶠ y, horizontalChain p (x, y) := by
  have hHfin := horizontalChain_finiteSupport p
  have hVfin := verticalChain_finiteSupport p
  have hA : Function.HasFiniteSupport (fun y => horizontalChain p (x - 1, y)) :=
    column_finiteSupport hHfin (x - 1)
  have hB : Function.HasFiniteSupport (fun y => horizontalChain p (x, y)) :=
    column_finiteSupport hHfin x
  have hC : Function.HasFiniteSupport (fun y => verticalChain p (x, y - 1)) := by
    change ((fun y : ℤ => y - 1) ⁻¹' Function.support (fun y => verticalChain p (x, y))).Finite
    exact Set.Finite.preimage (fun a _ b _ hab => by omega)
      (column_finiteSupport hVfin x)
  have hD : Function.HasFiniteSupport (fun y => verticalChain p (x, y)) :=
    column_finiteSupport hVfin x
  have hz : (∑ᶠ y, ((horizontalChain p (x - 1, y) - horizontalChain p (x, y)) +
      (verticalChain p (x, y - 1) - verticalChain p (x, y)))) = 0 := by
    rw [← finsum_zero]
    apply finsum_congr
    intro y
    have h := chain_divergence p (x, y)
    dsimp only at h ⊢
    linarith
  have hshift : (∑ᶠ y, verticalChain p (x, y - 1)) = ∑ᶠ y, verticalChain p (x, y) := by
    have hbij : Function.Bijective (fun y : ℤ => y - 1) := by
      constructor
      · intro a b hab
        dsimp only at hab
        omega
      · intro b
        exact ⟨b + 1, by ring⟩
    exact finsum_comp (fun y : ℤ => y - 1)
      (g := fun y => verticalChain p (x, y)) hbij
  rw [finsum_add_distrib
      (f := fun y => horizontalChain p (x - 1, y) - horizontalChain p (x, y))
      (g := fun y => verticalChain p (x, y - 1) - verticalChain p (x, y))
      (hA.sub hB) (hC.sub hD),
    finsum_sub_distrib
      (f := fun y => horizontalChain p (x - 1, y))
      (g := fun y => horizontalChain p (x, y)) hA hB,
    finsum_sub_distrib
      (f := fun y => verticalChain p (x, y - 1))
      (g := fun y => verticalChain p (x, y)) hC hD, hshift] at hz
  linarith

private lemma columnTotal_zero {u : ℤ × ℤ} (p : latticeGraph.Walk u u) (x : ℤ) :
    (∑ᶠ y, horizontalChain p (x, y)) = 0 := by
  let k : ℤ → ℤ := fun x => ∑ᶠ y, horizontalChain p (x, y)
  have hkfin : Function.HasFiniteSupport k := by
    apply Set.Finite.subset ((horizontalChain_finiteSupport p).image Prod.fst)
    intro z hz
    by_contra hzp
    apply hz
    change (∑ᶠ y, horizontalChain p (z, y)) = 0
    rw [← finsum_zero]
    apply finsum_congr
    intro y
    by_contra hne
    exact hzp ⟨(z, y), hne, rfl⟩
  have hper : Function.Periodic k 1 := by
    intro z
    change k (z + 1) = k z
    have h := columnTotal_pred p (z + 1)
    change k (z + 1 - 1) = k (z + 1) at h
    convert h.symm using 1 <;> ring
  obtain ⟨a, ha⟩ := hkfin.bddAbove
  have htop : k (a + 1) = 0 := by
    by_contra hne
    have hle : a + 1 ≤ a := ha hne
    omega
  have heq : k (a + 1) = k x := by
    have hh := (hper.int_mul (a + 1 - x)) x
    simp only [Int.cast_id, mul_one] at hh
    have harg : x + (a + 1 - x) = a + 1 := by ring
    rw [harg] at hh
    exact hh
  change k x = 0
  rw [← heq]
  exact htop

private lemma faceChain_vertical {u : ℤ × ℤ} (p : latticeGraph.Walk u u) (x y : ℤ) :
    faceChain (horizontalChain p) (x - 1, y) - faceChain (horizontalChain p) (x, y) =
      verticalChain p (x, y) := by
  let F := faceChain (horizontalChain p)
  let H := horizontalChain p
  let V := verticalChain p
  let K : ℤ → ℤ := fun t => F (x - 1, t) - F (x, t) - V (x, t)
  have hK : ∀ t, K (t + 1) = K t := by
    intro t
    have hr := faceChain_horizontal (horizontalChain_finiteSupport p) (x - 1) t
    have hl := faceChain_horizontal (horizontalChain_finiteSupport p) x t
    have hd := chain_divergence p (x, t + 1)
    simp only [Prod.fst, Prod.snd, add_sub_cancel_right] at hd
    change F (x - 1, t + 1) - F (x, t + 1) - V (x, t + 1) =
      F (x - 1, t) - F (x, t) - V (x, t)
    change F (x - 1, t + 1) = F (x - 1, t) + H (x - 1, t + 1) at hr
    change F (x, t + 1) = F (x, t) + H (x, t + 1) at hl
    linarith
  have hKzero : ∀ t, K t = 0 := by
    intro t
    obtain ⟨a, ha⟩ := (((horizontalChain_finiteSupport p).union
      (verticalChain_finiteSupport p)).image Prod.snd).bddBelow
    have hbase : K (a - 1) = 0 := by
      change F (x - 1, a - 1) - F (x, a - 1) - V (x, a - 1) = 0
      have hleft : F (x - 1, a - 1) = 0 := by
        apply columnPrefix_eq_zero_of_forall
        intro y hy
        change horizontalChain p (x - 1, y) = 0
        by_contra hne
        have hay : a ≤ y := ha ⟨(x - 1, y), Or.inl hne, rfl⟩
        omega
      have hright : F (x, a - 1) = 0 := by
        apply columnPrefix_eq_zero_of_forall
        intro y hy
        change horizontalChain p (x, y) = 0
        by_contra hne
        have hay : a ≤ y := ha ⟨(x, y), Or.inl hne, rfl⟩
        omega
      have hva : V (x, a - 1) = 0 := by
        change verticalChain p (x, a - 1) = 0
        by_contra hne
        have haa : a ≤ a - 1 := ha ⟨(x, a - 1), Or.inr hne, rfl⟩
        omega
      rw [hleft, hright, hva]
      ring
    have heq : K (a - 1) = K t := by
      have hp : Function.Periodic K 1 := hK
      have hh := (hp.int_mul (a - 1 - t)) t
      simp only [Int.cast_id, mul_one] at hh
      have harg : t + (a - 1 - t) = a - 1 := by ring
      rw [harg] at hh
      exact hh
    rw [← heq]
    exact hbase
  have h := hKzero y
  change F (x - 1, y) - F (x, y) - V (x, y) = 0 at h
  change F (x - 1, y) - F (x, y) = V (x, y)
  linarith


private lemma hasFiniteSupport_list_sum {α β : Type*} (l : List α) (f : α → β → ℤ)
    (hf : ∀ a ∈ l, Function.HasFiniteSupport (f a)) :
    Function.HasFiniteSupport (fun b => (l.map fun a => f a b).sum) := by
  induction l with
  | nil =>
      change (Function.support (fun _ : β => (0 : ℤ))).Finite
      simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhead := hf a (by simp)
      have htail := ih (fun a ha => hf a (by simp [ha]))
      apply Set.Finite.subset (hhead.union htail)
      intro b hb
      simp only [Set.mem_union]
      by_contra hn
      push_neg at hn
      apply Function.mem_support.mp hb
      have hf0 : f a b = 0 := by
        by_contra hne
        exact hn.1 (Function.mem_support.mpr hne)
      have ht0 : (l.map fun a => f a b).sum = 0 := by
        by_contra hne
        exact hn.2 (Function.mem_support.mpr hne)
      rw [hf0, ht0, add_zero]

private lemma finsum_list_sum {α β : Type*} (l : List α) (f : α → β → ℤ)
    (hf : ∀ a ∈ l, Function.HasFiniteSupport (f a)) :
    (∑ᶠ b, (l.map fun a => f a b).sum) = (l.map fun a => ∑ᶠ b, f a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hhead := hf a (by simp)
      have htail := hasFiniteSupport_list_sum l f (fun a ha => hf a (by simp [ha]))
      simp only [List.map_cons, List.sum_cons]
      rw [finsum_add_distrib
        (f := f a) (g := fun b => (l.map fun a => f a b).sum) hhead htail]
      rw [ih (fun a ha => hf a (by simp [ha]))]

private lemma horizontalTerm_finsum (d : latticeGraph.Dart)
    (E : ℤ × ℤ → ℤ) :
    (∑ᶠ z, horizontalTerm d z * E z) =
      if d.snd = east d.fst then E d.fst
      else if d.fst = east d.snd then -E d.snd else 0 := by
  by_cases he : d.snd = east d.fst
  · have hz : ∀ z, horizontalTerm d z * E z = if z = d.fst then E z else 0 := by
      intro z
      by_cases hdz : d.fst = z
      · subst z
        simp [horizontalTerm, he]
      · rw [horizontalTerm, if_pos he, if_neg hdz]
        simp [Ne.symm hdz]
    rw [finsum_congr hz]
    calc
      _ = (if d.fst = d.fst then E d.fst else 0) := by
        apply finsum_eq_single
        intro z hz
        exact if_neg hz
      _ = _ := by simp [he]
  · by_cases hw : d.fst = east d.snd
    · have hz : ∀ z, horizontalTerm d z * E z = if z = d.snd then -E z else 0 := by
        intro z
        by_cases hdz : d.snd = z
        · subst z
          rw [horizontalTerm, if_neg he, if_pos hw, if_pos rfl]
          simp
        · rw [horizontalTerm, if_neg he, if_pos hw, if_neg hdz]
          simp [Ne.symm hdz]
      rw [finsum_congr hz, if_neg he, if_pos hw]
      calc
        _ = (if d.snd = d.snd then -E d.snd else 0) := by
          apply finsum_eq_single
          intro z hz
          exact if_neg hz
        _ = -E d.snd := if_pos rfl
    · have hz : ∀ z, horizontalTerm d z * E z = 0 := by
        intro z
        rw [horizontalTerm, if_neg he, if_neg hw]
        simp
      rw [finsum_congr hz, finsum_zero, if_neg he, if_neg hw]

private lemma verticalTerm_finsum (d : latticeGraph.Dart)
    (N : ℤ × ℤ → ℤ) :
    (∑ᶠ z, verticalTerm d z * N z) =
      if d.snd = north d.fst then N d.fst
      else if d.fst = north d.snd then -N d.snd else 0 := by
  by_cases he : d.snd = north d.fst
  · have hz : ∀ z, verticalTerm d z * N z = if z = d.fst then N z else 0 := by
      intro z
      by_cases hdz : d.fst = z
      · subst z
        simp [verticalTerm, he]
      · rw [verticalTerm, if_pos he, if_neg hdz]
        simp [Ne.symm hdz]
    rw [finsum_congr hz]
    calc
      _ = (if d.fst = d.fst then N d.fst else 0) := by
        apply finsum_eq_single
        intro z hz
        exact if_neg hz
      _ = _ := by simp [he]
  · by_cases hw : d.fst = north d.snd
    · have hz : ∀ z, verticalTerm d z * N z = if z = d.snd then -N z else 0 := by
        intro z
        by_cases hdz : d.snd = z
        · subst z
          rw [verticalTerm, if_neg he, if_pos hw, if_pos rfl]
          simp
        · rw [verticalTerm, if_neg he, if_pos hw, if_neg hdz]
          simp [Ne.symm hdz]
      rw [finsum_congr hz, if_neg he, if_pos hw]
      calc
        _ = (if d.snd = d.snd then -N d.snd else 0) := by
          apply finsum_eq_single
          intro z hz
          exact if_neg hz
        _ = -N d.snd := if_pos rfl
    · have hz : ∀ z, verticalTerm d z * N z = 0 := by
        intro z
        rw [verticalTerm, if_neg he, if_neg hw]
        simp
      rw [finsum_congr hz, finsum_zero, if_neg he, if_neg hw]

private lemma dart_color_decomp (c : ℤ × ℤ → ZMod 3) (d : latticeGraph.Dart)
    (hne : c d.fst ≠ c d.snd) :
    (∑ᶠ z, horizontalTerm d z * eastStep c z) +
        (∑ᶠ z, verticalTerm d z * northStep c z) =
      colorIncrement (c d.fst) (c d.snd) := by
  rcases d with ⟨⟨a, b⟩, hd⟩
  change ColoringAdjacent a b at hd
  change c a ≠ c b at hne
  have hskew := colorIncrement_swap_bridge hne
  rcases hd with h | h | h | h
  · subst b
    simp [horizontalTerm_finsum, verticalTerm_finsum, eastStep, northStep,
      east, north, Prod.ext_iff]
  · subst a
    have hh : ¬ b = east (east b) := by
      intro h
      have h' := congrArg Prod.fst h
      simp [east] at h'
      omega
    have hv₁ : ¬ b = north (east b) := by simp [east, north, Prod.ext_iff]
    have hv₂ : ¬ east b = north b := by simp [east, north, Prod.ext_iff]
    simp [horizontalTerm_finsum, verticalTerm_finsum, eastStep, northStep, hh, hv₁, hv₂]
    rw [hskew]
    simp
  · subst b
    simp [horizontalTerm_finsum, verticalTerm_finsum, eastStep, northStep,
      east, north, Prod.ext_iff]
  · subst a
    have hh₁ : ¬ b = east (north b) := by simp [east, north, Prod.ext_iff]
    have hh₂ : ¬ north b = east b := by simp [east, north, Prod.ext_iff]
    have hv : ¬ b = north (north b) := by
      intro h
      have h' := congrArg Prod.snd h
      simp [north] at h'
      omega
    simp [horizontalTerm_finsum, verticalTerm_finsum, eastStep, northStep, hh₁, hh₂, hv]
    rw [hskew]
    simp

private lemma walkIntegral_eq_sum_darts {u v : ℤ × ℤ}
    (δ : ℤ × ℤ → ℤ × ℤ → ℤ) (p : latticeGraph.Walk u v) :
    walkIntegral δ p = (p.darts.map fun d => δ d.fst d.snd).sum := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [walkIntegral, ih]


private lemma horizontalTerm_weight_finiteSupport (d : latticeGraph.Dart)
    (E : ℤ × ℤ → ℤ) : Function.HasFiniteSupport (fun z => horizontalTerm d z * E z) := by
  apply Set.Finite.subset ((Set.finite_singleton d.snd).insert d.fst)
  intro z hz
  by_cases hf : d.fst = z
  · exact Set.mem_insert_iff.mpr (Or.inl hf.symm)
  · by_cases hs : d.snd = z
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr hs.symm))
    · exfalso
      apply Function.mem_support.mp hz
      by_cases he : d.snd = east d.fst
      · rw [horizontalTerm, if_pos he, if_neg hf]
        simp
      · by_cases hw : d.fst = east d.snd
        · rw [horizontalTerm, if_neg he, if_pos hw, if_neg hs]
          simp
        · rw [horizontalTerm, if_neg he, if_neg hw]
          simp

private lemma verticalTerm_weight_finiteSupport (d : latticeGraph.Dart)
    (N : ℤ × ℤ → ℤ) : Function.HasFiniteSupport (fun z => verticalTerm d z * N z) := by
  apply Set.Finite.subset ((Set.finite_singleton d.snd).insert d.fst)
  intro z hz
  by_cases hf : d.fst = z
  · exact Set.mem_insert_iff.mpr (Or.inl hf.symm)
  · by_cases hs : d.snd = z
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr hs.symm))
    · exfalso
      apply Function.mem_support.mp hz
      by_cases he : d.snd = north d.fst
      · rw [verticalTerm, if_pos he, if_neg hf]
        simp
      · by_cases hw : d.fst = north d.snd
        · rw [verticalTerm, if_neg he, if_pos hw, if_neg hs]
          simp
        · rw [verticalTerm, if_neg he, if_neg hw]
          simp

private lemma walkIntegral_eq_edgeChains (c : ℤ × ℤ → ZMod 3) {u v : ℤ × ℤ}
    (p : latticeGraph.Walk u v)
    (hc : ∀ d ∈ p.darts, c d.fst ≠ c d.snd) :
    walkIntegral (fun a b => colorIncrement (c a) (c b)) p =
      (∑ᶠ z, horizontalChain p z * eastStep c z) +
      ∑ᶠ z, verticalChain p z * northStep c z := by
  rw [walkIntegral_eq_sum_darts]
  calc
    _ = (p.darts.map fun d =>
        (∑ᶠ z, horizontalTerm d z * eastStep c z) +
        ∑ᶠ z, verticalTerm d z * northStep c z).sum := by
      apply congrArg List.sum
      apply List.map_eq_map_iff.mpr
      intro d hd
      exact (dart_color_decomp c d (hc d hd)).symm
    _ = (p.darts.map fun d => ∑ᶠ z, horizontalTerm d z * eastStep c z).sum +
        (p.darts.map fun d => ∑ᶠ z, verticalTerm d z * northStep c z).sum :=
      List.sum_map_add
    _ = (∑ᶠ z, (p.darts.map fun d => horizontalTerm d z * eastStep c z).sum) +
        ∑ᶠ z, (p.darts.map fun d => verticalTerm d z * northStep c z).sum := by
      congr 1
      · exact (finsum_list_sum p.darts _ (fun d hd =>
          horizontalTerm_weight_finiteSupport d (eastStep c))).symm
      · exact (finsum_list_sum p.darts _ (fun d hd =>
          verticalTerm_weight_finiteSupport d (northStep c))).symm
    _ = _ := by
      congr 1
      · apply finsum_congr
        intro z
        exact List.sum_map_mul_right p.darts (fun d => horizontalTerm d z)
          (eastStep c z)
      · apply finsum_congr
        intro z
        exact List.sum_map_mul_right p.darts (fun d => verticalTerm d z)
          (northStep c z)


private def south (z : ℤ × ℤ) : ℤ × ℤ := (z.1, z.2 - 1)
private def west (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - 1, z.2)

private def faceCurl (c : ℤ × ℤ → ZMod 3) (z : ℤ × ℤ) : ℤ :=
  eastStep c z + northStep c (east z) - eastStep c (north z) - northStep c z

private lemma finiteSupport_mul_left {α : Type*} {F : α → ℤ}
    (hF : Function.HasFiniteSupport F) (G : α → ℤ) :
    Function.HasFiniteSupport (fun z => F z * G z) := by
  apply Set.Finite.subset hF
  intro z hz
  apply Function.mem_support.mpr
  intro hzero
  apply Function.mem_support.mp hz
  simp [hzero]

private lemma finiteSupport_comp_injective {α β : Type*} {F : β → ℤ}
    (hF : Function.HasFiniteSupport F) (e : α → β) (he : Function.Injective e) :
    Function.HasFiniteSupport (fun z => F (e z)) := by
  change (e ⁻¹' Function.support F).Finite
  exact Set.Finite.preimage he.injOn hF

private lemma north_bijective : Function.Bijective north := by
  constructor
  · rintro ⟨ax, ay⟩ ⟨bx, bY⟩ hab
    simp only [north, Prod.mk.injEq] at hab
    apply Prod.ext hab.1
    dsimp only
    omega
  · rintro ⟨x, y⟩
    refine ⟨(x, y - 1), ?_⟩
    apply Prod.ext <;> simp [north]

private lemma east_bijective : Function.Bijective east := by
  constructor
  · rintro ⟨ax, ay⟩ ⟨bx, bY⟩ hab
    simp only [east, Prod.mk.injEq] at hab
    apply Prod.ext
    · dsimp only
      omega
    · exact hab.2
  · rintro ⟨x, y⟩
    refine ⟨(x - 1, y), ?_⟩
    apply Prod.ext <;> simp [east]

private lemma finsum_add_sub_sub {α : Type*} {A B C D : α → ℤ}
    (hA : Function.HasFiniteSupport A) (hB : Function.HasFiniteSupport B)
    (hC : Function.HasFiniteSupport C) (hD : Function.HasFiniteSupport D) :
    (∑ᶠ z, (A z + B z - C z - D z)) =
      (∑ᶠ z, A z) + (∑ᶠ z, B z) - (∑ᶠ z, C z) - ∑ᶠ z, D z := by
  rw [finsum_sub_distrib
    (f := fun z => A z + B z - C z) (g := D) ((hA.add hB).sub hC) hD]
  rw [finsum_sub_distrib (f := fun z => A z + B z) (g := C) (hA.add hB) hC]
  rw [finsum_add_distrib (f := A) (g := B) hA hB]

private lemma faceChain_sum_eq_edgeChains {u : ℤ × ℤ} (p : latticeGraph.Walk u u)
    (c : ℤ × ℤ → ZMod 3) :
    (∑ᶠ z, faceChain (horizontalChain p) z * faceCurl c z) =
      (∑ᶠ z, horizontalChain p z * eastStep c z) +
      ∑ᶠ z, verticalChain p z * northStep c z := by
  let F := faceChain (horizontalChain p)
  let H := horizontalChain p
  let V := verticalChain p
  let E := eastStep c
  let N := northStep c
  have hHfin := horizontalChain_finiteSupport p
  have hFfin : Function.HasFiniteSupport F :=
    faceChain_finiteSupport hHfin (columnTotal_zero p)
  have hFsfin : Function.HasFiniteSupport (fun z => F (south z)) :=
    finiteSupport_comp_injective hFfin south (by
      rintro ⟨ax, ay⟩ ⟨bx, bY⟩ hab
      simp only [south, Prod.mk.injEq] at hab
      apply Prod.ext hab.1
      dsimp only
      omega)
  have hFwfin : Function.HasFiniteSupport (fun z => F (west z)) :=
    finiteSupport_comp_injective hFfin west (by
      rintro ⟨ax, ay⟩ ⟨bx, bY⟩ hab
      simp only [west, Prod.mk.injEq] at hab
      apply Prod.ext
      · dsimp only
        omega
      · exact hab.2)
  have hEN : (∑ᶠ z, F z * E (north z)) = ∑ᶠ z, F (south z) * E z := by
    have hh := finsum_comp north (g := fun z => F (south z) * E z) north_bijective
    simpa [south, north] using hh
  have hNE : (∑ᶠ z, F z * N (east z)) = ∑ᶠ z, F (west z) * N z := by
    have hh := finsum_comp east (g := fun z => F (west z) * N z) east_bijective
    simpa [west, east] using hh
  have hE : (∑ᶠ z, F z * E z) - (∑ᶠ z, F z * E (north z)) =
      ∑ᶠ z, H z * E z := by
    rw [hEN]
    rw [← finsum_sub_distrib
      (f := fun z => F z * E z) (g := fun z => F (south z) * E z)
      (finiteSupport_mul_left hFfin E) (finiteSupport_mul_left hFsfin E)]
    apply finsum_congr
    rintro ⟨x, y⟩
    have hr := faceChain_horizontal hHfin x (y - 1)
    change F (x, y) * E (x, y) - F (south (x, y)) * E (x, y) = H (x, y) * E (x, y)
    have hr' : F (x, y) = F (x, y - 1) + H (x, y) := by
      simpa [F, H, south] using hr
    simp only [south]
    rw [hr']
    ring
  have hV : (∑ᶠ z, F z * N (east z)) - (∑ᶠ z, F z * N z) =
      ∑ᶠ z, V z * N z := by
    rw [hNE]
    rw [← finsum_sub_distrib
      (f := fun z => F (west z) * N z) (g := fun z => F z * N z)
      (finiteSupport_mul_left hFwfin N) (finiteSupport_mul_left hFfin N)]
    apply finsum_congr
    rintro ⟨x, y⟩
    have hv := faceChain_vertical p x y
    change F (west (x, y)) * N (x, y) - F (x, y) * N (x, y) = V (x, y) * N (x, y)
    change F (x - 1, y) - F (x, y) = V (x, y) at hv
    simp only [west]
    linear_combination N (x, y) * hv
  calc
    _ = ∑ᶠ z, (F z * E z + F z * N (east z) -
        F z * E (north z) - F z * N z) := by
      apply finsum_congr
      intro z
      simp only [faceCurl]
      dsimp only [E, N]
      ring
    _ = (∑ᶠ z, F z * E z) + (∑ᶠ z, F z * N (east z)) -
        (∑ᶠ z, F z * E (north z)) - ∑ᶠ z, F z * N z := by
      apply finsum_add_sub_sub
      · exact finiteSupport_mul_left hFfin E
      · exact finiteSupport_mul_left hFfin (fun z => N (east z))
      · exact finiteSupport_mul_left hFfin (fun z => E (north z))
      · exact finiteSupport_mul_left hFfin N
    _ = ((∑ᶠ z, F z * E z) - (∑ᶠ z, F z * E (north z))) +
        ((∑ᶠ z, F z * N (east z)) - (∑ᶠ z, F z * N z)) := by ring
    _ = _ := by rw [hE, hV]


private def ambientHom (D : Set (ℤ × ℤ)) : (latticeGraph.induce D) →g latticeGraph where
  toFun := Subtype.val
  map_rel' := fun h => h

private lemma outside_face_values {u : ℤ × ℤ} (p : latticeGraph.Walk u u)
    {q : ℤ × ℤ} (hq : q ∉ p.support) :
    let F := faceChain (horizontalChain p)
    (F q = F (west q) ∧ F q = F (south q) ∧ F q = F (west (south q))) := by
  dsimp only
  have hHq : horizontalChain p q = 0 := horizontalChain_eq_zero_of_fst p hq
  have hVq : verticalChain p q = 0 := verticalChain_eq_zero_of_fst p hq
  have hVs : verticalChain p (south q) = 0 := by
    apply verticalChain_eq_zero_of_snd p
    simpa [south, north] using hq
  have hv := faceChain_vertical p q.1 q.2
  have hvs := faceChain_vertical p q.1 (q.2 - 1)
  have hh := faceChain_horizontal (horizontalChain_finiteSupport p) q.1 (q.2 - 1)
  simp only [sub_add_cancel] at hh
  change faceChain (horizontalChain p) (west q) -
    faceChain (horizontalChain p) q = verticalChain p q at hv
  change faceChain (horizontalChain p) (west (south q)) -
    faceChain (horizontalChain p) (south q) = verticalChain p (south q) at hvs
  change faceChain (horizontalChain p) q = faceChain (horizontalChain p) (south q) +
    horizontalChain p q at hh
  rw [hVq] at hv
  rw [hVs] at hvs
  rw [hHq] at hh
  refine ⟨?_, ?_, ?_⟩
  · linarith [hv]
  · linarith [hh]
  · linarith [hv, hvs]

private lemma face_eq_of_outside_step {u : ℤ × ℤ} (p : latticeGraph.Walk u u)
    {q r : ℤ × ℤ} (hq : q ∉ p.support) (hr : r ∉ p.support)
    (hqr : ColoringAdjacent q r) :
    faceChain (horizontalChain p) q = faceChain (horizontalChain p) r := by
  have hqv := outside_face_values p hq
  have hrv := outside_face_values p hr
  rcases hqr with h | h | h | h
  · change r = east q at h
    subst r
    have hw : west (east q) = q := by apply Prod.ext <;> simp [west, east]
    rw [hw] at hrv
    exact hrv.1.symm
  · change east r = q at h
    have hqeq : r = west q := by
      rw [← h]
      apply Prod.ext <;> simp [west, east]
    subst r
    exact hqv.1
  · change r = north q at h
    subst r
    have hs : south (north q) = q := by apply Prod.ext <;> simp [south, north]
    rw [hs] at hrv
    exact hrv.2.1.symm
  · change north r = q at h
    have hqeq : r = south q := by
      rw [← h]
      apply Prod.ext <;> simp [south, north]
    subst r
    exact hqv.2.1

private lemma face_eq_of_outside_walk {D : Set (ℤ × ℤ)} {u : ℤ × ℤ}
    (p : latticeGraph.Walk u u) {q r : ℤ × ℤ}
    (hsupp : ∀ z ∈ p.support, z ∈ D)
    (w : latticeGraph.Walk q r) (hw : ∀ z ∈ w.support, z ∉ D) :
    faceChain (horizontalChain p) q = faceChain (horizontalChain p) r := by
  induction w with
  | nil => rfl
  | @cons q s r hqs w ih =>
      have hq : q ∉ p.support := by
        intro hqp
        exact hw q (by simp) (hsupp q hqp)
      have hs : s ∉ p.support := by
        intro hsp
        exact hw s (by simp) (hsupp s hsp)
      have hstep := face_eq_of_outside_step p hq hs hqs
      have htail : faceChain (horizontalChain p) s = faceChain (horizontalChain p) r := by
        apply ih
        intro z hz
        exact hw z (by simp [hz])
      exact hstep.trans htail

private lemma exists_far_outside_face_zero {D : Set (ℤ × ℤ)} {u : ℤ × ℤ}
    (p : latticeGraph.Walk u u) (hD : D.Finite) :
    ∃ r : ℤ × ℤ, r ∉ D ∧ faceChain (horizontalChain p) r = 0 := by
  let hF := faceChain_finiteSupport (horizontalChain_finiteSupport p) (columnTotal_zero p)
  obtain ⟨a, ha⟩ := (hD.union hF).image Prod.fst |>.bddAbove
  refine ⟨(a + 1, 0), ?_, ?_⟩
  · intro hr
    have hle : a + 1 ≤ a := ha ⟨(a + 1, 0), Or.inl hr, rfl⟩
    omega
  · by_contra hr
    have hle : a + 1 ≤ a := ha ⟨(a + 1, 0), Or.inr hr, rfl⟩
    omega

private lemma face_eq_zero_of_outside_corner {D : Set (ℤ × ℤ)} {u : ℤ × ℤ}
    (p : latticeGraph.Walk u u) (hD : D.Finite)
    (hconn : (latticeGraph.induce Dᶜ).Connected)
    (hsupp : ∀ z ∈ p.support, z ∈ D) {z q : ℤ × ℤ}
    (hq : q ∉ D) (hqeq : q = z ∨ q = east z ∨ q = north z ∨ q = east (north z)) :
    faceChain (horizontalChain p) z = 0 := by
  have hqp : q ∉ p.support := by
    intro hp
    exact hq (hsupp q hp)
  have hlocal := outside_face_values p hqp
  have hface : faceChain (horizontalChain p) z = faceChain (horizontalChain p) q := by
    rcases hqeq with rfl | rfl | rfl | rfl
    · rfl
    · have h := hlocal.1
      rw [show west (east z) = z by apply Prod.ext <;> simp [west, east]] at h
      exact h.symm
    · have h := hlocal.2.1
      rw [show south (north z) = z by apply Prod.ext <;> simp [south, north]] at h
      exact h.symm
    · have h := hlocal.2.2
      rw [show west (south (east (north z))) = z by
        apply Prod.ext <;> simp [west, south, east, north]] at h
      exact h.symm
  obtain ⟨r, hrD, hrF⟩ := exists_far_outside_face_zero p hD
  let qc : ↥Dᶜ := ⟨q, hq⟩
  let rc : ↥Dᶜ := ⟨r, hrD⟩
  let w := (hconn.preconnected qc rc).some
  let wa := w.map (ambientHom Dᶜ)
  have hwa : ∀ v ∈ wa.support, v ∉ D := by
    intro v hv
    rw [SimpleGraph.Walk.support_map] at hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact a.property
  have hconst := face_eq_of_outside_walk p hsupp wa hwa
  change faceChain (horizontalChain p) q = faceChain (horizontalChain p) r at hconst
  rw [hface, hconst, hrF]


/-- Arbitrary ambient extension used only as notation on edges and faces whose
endpoints have already been proved to lie in `D`. -/
private noncomputable def extendedColor (D : Set (ℤ × ℤ)) (c : D → ZMod 3) :
    ℤ × ℤ → ZMod 3 := by
  classical
  exact fun v => if hv : v ∈ D then c ⟨v, hv⟩ else 0

@[simp] private lemma extendedColor_of_mem {D : Set (ℤ × ℤ)} {c : D → ZMod 3}
    {v : ℤ × ℤ} (hv : v ∈ D) : extendedColor D c v = c ⟨v, hv⟩ := by
  simp [extendedColor, hv]

private lemma extendedColor_ne_of_adj {D : Set (ℤ × ℤ)} {c : D → ZMod 3}
    (hc : IsProperColoringOn D c) {v w : ℤ × ℤ} (hv : v ∈ D) (hw : w ∈ D)
    (hvw : ColoringAdjacent v w) : extendedColor D c v ≠ extendedColor D c w := by
  rw [extendedColor_of_mem hv, extendedColor_of_mem hw]
  exact hc (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hvw

private lemma faceCurl_zero_of_proper_four {c : ℤ × ℤ → ZMod 3} {z : ℤ × ℤ}
    (hba : c (east z) ≠ c z) (hde : c (east (north z)) ≠ c (north z))
    (hea : c (north z) ≠ c z) (hdb : c (east (north z)) ≠ c (east z)) :
    faceCurl c z = 0 := by
  have hp := colorIncrement_plaquette (c z) (c (east z)) (c (east (north z)))
    (c (north z)) hba hde hea hdb
  simp only [faceCurl, eastStep, northStep]
  rw [show north (east z) = east (north z) by
    apply Prod.ext <;> simp [east, north]]
  linear_combination hp

private lemma faceTerm_eq_zero {D : Set (ℤ × ℤ)} {u : ℤ × ℤ}
    (p : latticeGraph.Walk u u) (hD : D.Finite)
    (hconn : (latticeGraph.induce Dᶜ).Connected)
    (hsupp : ∀ z ∈ p.support, z ∈ D) {c : D → ZMod 3}
    (hc : IsProperColoringOn D c) (z : ℤ × ℤ) :
    faceChain (horizontalChain p) z * faceCurl (extendedColor D c) z = 0 := by
  by_cases hz : z ∈ D
  · by_cases he : east z ∈ D
    · by_cases hn : north z ∈ D
      · by_cases hne : east (north z) ∈ D
        · have hba : extendedColor D c (east z) ≠ extendedColor D c z :=
            extendedColor_ne_of_adj hc he hz (Or.inr (Or.inl rfl))
          have hde : extendedColor D c (east (north z)) ≠ extendedColor D c (north z) :=
            extendedColor_ne_of_adj hc hne hn (Or.inr (Or.inl rfl))
          have hea : extendedColor D c (north z) ≠ extendedColor D c z :=
            extendedColor_ne_of_adj hc hn hz (Or.inr (Or.inr (Or.inr rfl)))
          have hdb : extendedColor D c (east (north z)) ≠ extendedColor D c (east z) := by
            apply extendedColor_ne_of_adj hc hne he
            exact Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [east, north])))
          rw [faceCurl_zero_of_proper_four hba hde hea hdb, mul_zero]
        · have hzero := face_eq_zero_of_outside_corner p hD hconn hsupp hne
            (Or.inr (Or.inr (Or.inr rfl)))
          rw [hzero, zero_mul]
      · have hzero := face_eq_zero_of_outside_corner p hD hconn hsupp hn
          (Or.inr (Or.inr (Or.inl rfl)))
        rw [hzero, zero_mul]
    · have hzero := face_eq_zero_of_outside_corner p hD hconn hsupp he
        (Or.inr (Or.inl rfl))
      rw [hzero, zero_mul]
  · have hzero := face_eq_zero_of_outside_corner p hD hconn hsupp hz (Or.inl rfl)
    rw [hzero, zero_mul]


private lemma mem_ambient_support {D : Set (ℤ × ℤ)} {v : D}
    (p : (latticeGraph.induce D).Walk v v) {z : ℤ × ℤ}
    (hz : z ∈ (p.map (ambientHom D)).support) : z ∈ D := by
  rw [SimpleGraph.Walk.support_map] at hz
  obtain ⟨a, ha, hza⟩ := List.mem_map.mp hz
  rw [← hza]
  exact a.property

private lemma ambient_dart_color_ne {D : Set (ℤ × ℤ)} {v : D}
    (p : (latticeGraph.induce D).Walk v v) {c : D → ZMod 3}
    (hc : IsProperColoringOn D c) (d : latticeGraph.Dart)
    (hd : d ∈ (p.map (ambientHom D)).darts) :
    extendedColor D c d.fst ≠ extendedColor D c d.snd := by
  have hfstMem := (p.map (ambientHom D)).dart_fst_mem_support_of_mem_darts hd
  have hsndMem := (p.map (ambientHom D)).dart_snd_mem_support_of_mem_darts hd
  have hfst := mem_ambient_support p hfstMem
  have hsnd := mem_ambient_support p hsndMem
  rw [extendedColor_of_mem hfst, extendedColor_of_mem hsnd]
  exact hc d.adj

private lemma walkIntegral_ambient {D : Set (ℤ × ℤ)} {v : D}
    (p : (latticeGraph.induce D).Walk v v) (c : D → ZMod 3) :
    walkIntegral (fun x y => colorIncrement (extendedColor D c x) (extendedColor D c y))
      (p.map (ambientHom D)) =
      walkIntegral (fun x y : D => colorIncrement (c x) (c y)) p := by
  rw [walkIntegral_map_bridge]
  have hfun : (fun x y : D => colorIncrement (extendedColor D c ((ambientHom D) x))
      (extendedColor D c ((ambientHom D) y))) =
      (fun x y : D => colorIncrement (c x) (c y)) := by
    funext x y
    change colorIncrement (extendedColor D c (x : ℤ × ℤ))
      (extendedColor D c (y : ℤ × ℤ)) = colorIncrement (c x) (c y)
    rw [extendedColor_of_mem x.property, extendedColor_of_mem y.property]
  rw [hfun]

/-- **Finite-domain planar bridge.**  On a finite graph-theoretically simply
connected subset of the square lattice, every proper three-colouring has zero
signed colour circulation on every closed induced-lattice walk. -/
theorem colorCurlFreeOn_of_isFiniteSimplyConnected :
    ∀ {D : Set (ℤ × ℤ)}, IsFiniteSimplyConnected D →
      ∀ c : D → ZMod 3, IsProperColoringOn D c → ColorCurlFreeOn D c := by
  intro D hD c hc v p
  let pa := p.map (ambientHom D)
  have hsupp : ∀ z ∈ pa.support, z ∈ D := by
    intro z hz
    exact mem_ambient_support p hz
  have hc' : ∀ d ∈ pa.darts, extendedColor D c d.fst ≠ extendedColor D c d.snd := by
    intro d hd
    exact ambient_dart_color_ne p hc d hd
  have hdecomp := walkIntegral_eq_edgeChains (extendedColor D c) pa hc'
  have hgreen := faceChain_sum_eq_edgeChains pa (extendedColor D c)
  have hzero : (∑ᶠ z, faceChain (horizontalChain pa) z *
      faceCurl (extendedColor D c) z) = 0 := by
    rw [← finsum_zero]
    apply finsum_congr
    intro z
    exact faceTerm_eq_zero pa hD.1 hD.2.2 hsupp hc z
  have hamb : walkIntegral
      (fun x y => colorIncrement (extendedColor D c x) (extendedColor D c y)) pa = 0 := by
    calc
      _ = _ := hdecomp
      _ = _ := hgreen.symm
      _ = 0 := hzero
  exact (walkIntegral_ambient p c).symm.trans hamb

/-- Alias with the predicate placed after the colouring, convenient for clients. -/
theorem colorCurlFreeOn_isFiniteSimplyConnected {D : Set (ℤ × ℤ)}
    (hD : IsFiniteSimplyConnected D) (c : D → ZMod 3)
    (hc : IsProperColoringOn D c) : ColorCurlFreeOn D c :=
  colorCurlFreeOn_of_isFiniteSimplyConnected hD c hc

end SquareIce.RaySpinkaGeneralHeight
