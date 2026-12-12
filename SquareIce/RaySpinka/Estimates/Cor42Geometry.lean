import SquareIce.RaySpinka.Exploration.GenuineTrace

/-!
# Deterministic geometry for Ray--Spinka Corollary 4.2

Source: Gourab Ray and Yinon Spinka, arXiv:2004.00028v1, page 9,
`cor:monochromatic_loop` (TeX `lem:monochromatic_loop`).  This module proves
two deterministic parts of the bounded-oscillation argument.  First, adding
an even constant to a height preserves every genuine outermost essential
circuit and enclosed domain and shifts all recorded levels by that constant.
Second, in the `0 ≤ middle - lower ≤ 20` sandwich, a gap of at least `26`
between two essential lower levels forces every nearest-neighbour path from
one circuit to the other to visit a multiple-of-six level of `middle`.

The second theorem is deliberately only a discrete intermediate-value
statement.  It does not promote the visited vertices to a surrounding
`×`-loop, and it proves neither the FKG coupling nor any loop-count or random
walk estimate.  Consequently this is not Corollary 4.2 itself.  The source's
citation of (4.1) for the contained-loop lower bound is also not used here;
the mathematical input for that bound is (4.2).
-/

namespace SquareIce.RaySpinka.Cor42Geometry

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

private lemma exists_six_multiple_Icc_of_gap {a b : ℤ} (hab : a + 6 ≤ b) :
    ∃ m : ℤ, a ≤ 6 * m ∧ 6 * m ≤ b := by
  refine ⟨(a + 5) / 6, ?_, ?_⟩ <;> omega

lemma exists_six_multiple_of_twenty_gap
    {H₀ H₁ x y : ℤ} (hgap : 26 ≤ |H₁ - H₀|)
    (hx₀ : H₀ ≤ x) (hx₁ : x ≤ H₀ + 20)
    (hy₀ : H₁ ≤ y) (hy₁ : y ≤ H₁ + 20) :
    ∃ q : ℤ, q % 6 = 0 ∧ ((x ≤ q ∧ q ≤ y) ∨ (y ≤ q ∧ q ≤ x)) := by
  by_cases h : 0 ≤ H₁ - H₀
  · rw [abs_of_nonneg h] at hgap
    have hxy : x + 6 ≤ y := by omega
    obtain ⟨m, hxm, hmy⟩ := exists_six_multiple_Icc_of_gap hxy
    exact ⟨6 * m, by omega, Or.inl ⟨hxm, hmy⟩⟩
  · have h' : H₁ - H₀ ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos h'] at hgap
    have hyx : y + 6 ≤ x := by omega
    obtain ⟨m, hym, hmx⟩ := exists_six_multiple_Icc_of_gap hyx
    exact ⟨6 * m, by omega, Or.inr ⟨hym, hmx⟩⟩

/-- Discrete intermediate value along a nearest-neighbour path. -/
private lemma exists_on_path_of_between_left {h : ℤ × ℤ → ℤ} (hh : IsHeight h)
    {m : ℤ} : ∀ {γ : List (ℤ × ℤ)}, γ.IsChain ColoringAdjacent →
      ∀ (hne : γ ≠ []), h (γ.head hne) ≤ m → m ≤ h (γ.getLast hne) →
        ∃ z ∈ γ, h z = m := by
  intro γ
  induction γ with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons a l ih =>
      intro hchain hne ha hlast
      simp only [List.head_cons] at ha
      by_cases ham : h a = m
      · exact ⟨a, by simp, ham⟩
      have ha' : h a < m := by omega
      cases l with
      | nil => simp at ha' hlast ham; omega
      | cons b l =>
          by_cases hbm : h b = m
          · exact ⟨b, by simp, hbm⟩
          have hab : ColoringAdjacent a b := (List.isChain_cons_cons.mp hchain).1
          have habheight := (isHeight_iff_adjacent h).mp hh a b hab
          have hor : h a - h b = 1 ∨ h a - h b = -1 :=
            (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habheight
          have hb : h b ≤ m := by omega
          have hlast' : m ≤ h ((b :: l).getLast (by simp)) := by
            simpa only [List.getLast_cons_cons] using hlast
          obtain ⟨z, hz, hzm⟩ := ih (List.isChain_cons_cons.mp hchain).2
            (by simp) hb hlast'
          exact ⟨z, by simp [hz], hzm⟩

/-- Either orientation of the endpoint inequalities forces a visit to `m`. -/
lemma exists_on_path_of_between {h : ℤ × ℤ → ℤ} (hh : IsHeight h)
    {γ : List (ℤ × ℤ)} (hchain : γ.IsChain ColoringAdjacent)
    (hne : γ ≠ []) {m : ℤ}
    (hbetween : (h (γ.head hne) ≤ m ∧ m ≤ h (γ.getLast hne)) ∨
      (h (γ.getLast hne) ≤ m ∧ m ≤ h (γ.head hne))) :
    ∃ z ∈ γ, h z = m := by
  rcases hbetween with hb | hb
  · exact exists_on_path_of_between_left hh hchain hne hb.1 hb.2
  · let g : ℤ × ℤ → ℤ := fun z => -h z
    have hg : IsHeight g := by
      rw [isHeight_iff_adjacent]
      intro v w hvw
      have hstep := (isHeight_iff_adjacent h).mp hh v w hvw
      change |g v - g w| = 1
      dsimp [g]
      rw [show -h v - -h w = -(h v - h w) by ring, abs_neg]
      exact hstep
    have hleft : g (γ.head hne) ≤ -m := by dsimp [g]; omega
    have hright : -m ≤ g (γ.getLast hne) := by dsimp [g]; omega
    obtain ⟨z, hz, hzm⟩ := exists_on_path_of_between_left hg hchain hne hleft hright
    exact ⟨z, hz, by dsimp [g] at hzm; omega⟩

/-- Add `2*a` to every height. -/
def verticalHeightShift (a : ℤ) (h : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  fun z => h z + 2 * a

/-- The deterministic order relation obtained in the bounded-oscillation
argument: `upper = lower + 20` and `lower ≤ middle ≤ upper`. -/
def TwentyBoundedSandwich (lower middle upper : ℤ × ℤ → ℤ) : Prop :=
  (∀ z, lower z ≤ middle z) ∧ (∀ z, middle z ≤ upper z) ∧
    upper = verticalHeightShift 10 lower

lemma TwentyBoundedSandwich.middle_le_upper {lower middle upper : ℤ × ℤ → ℤ}
    (hs : TwentyBoundedSandwich lower middle upper) (z : ℤ × ℤ) :
    lower z ≤ middle z ∧ middle z ≤ upper z := ⟨hs.1 z, hs.2.1 z⟩

lemma TwentyBoundedSandwich.middle_le_lower_add_twenty
    {lower middle upper : ℤ × ℤ → ℤ}
    (hs : TwentyBoundedSandwich lower middle upper) (z : ℤ × ℤ) :
    lower z ≤ middle z ∧ middle z ≤ lower z + 20 := by
  refine ⟨hs.1 z, (hs.2.1 z).trans_eq ?_⟩
  rw [hs.2.2]
  rfl

open LoopGeometry

/-- Canonical image of an essential loop under a constant vertical shift. -/
def shiftEssentialLoopDatum {v : ℤ × ℤ} {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (a : ℤ) :
    EssentialLoopDatum (verticalHeightShift a h) v where
  certificate :=
    { circuit := parent.certificate.circuit
      enclosed := parent.certificate.enclosed
      exterior := parent.certificate.exterior
      target_mem := parent.certificate.target_mem
      circuit_subset := parent.certificate.circuit_subset
      exterior_not_mem := parent.certificate.exterior_not_mem
      exterior_not_circuit := parent.certificate.exterior_not_circuit
      separates := parent.certificate.separates
      level := by
        intro z hz
        change (h z + 2 * a) % 2 = 0
        rw [parent.exact_level z hz]
        have hp := parent.height_even
        omega
      circuit_ne := parent.certificate.circuit_ne }
  height := parent.height + 2 * a
  exact_level := by
    intro z hz
    change h z + 2 * a = parent.height + 2 * a
    rw [parent.exact_level z hz]

@[simp] lemma shiftEssentialLoopDatum_enclosed {v : ℤ × ℤ}
    {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v) (a : ℤ) :
    (shiftEssentialLoopDatum parent a).certificate.enclosed =
      parent.certificate.enclosed := rfl

@[simp] lemma shiftEssentialLoopDatum_circuit {v : ℤ × ℤ}
    {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v) (a : ℤ) :
    (shiftEssentialLoopDatum parent a).certificate.circuit =
      parent.certificate.circuit := rfl

@[simp] lemma shiftEssentialLoopDatum_height {v : ℤ × ℤ}
    {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v) (a : ℤ) :
    (shiftEssentialLoopDatum parent a).height = parent.height + 2 * a := rfl

lemma circuitHeight_verticalHeightShift {v : ℤ × ℤ} (γ : LoopGeometry v)
    (h : ℤ × ℤ → ℤ) (a : ℤ) :
    circuitHeight γ (verticalHeightShift a h) = circuitHeight γ h + 2 * a := by
  rfl

lemma essentialChildGeometry_verticalShift {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {γ : LoopGeometry v}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a)
    (hγ : EssentialChildGeometry γ parent) : EssentialChildGeometry γ parent' := by
  have hc : circuitHeight γ h' = circuitHeight γ h + 2 * a := by
    change h' (γ.circuit.head γ.circuit_ne) = _
    rw [hshift]
    exact circuitHeight_verticalHeightShift γ h a
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hdomains] using hγ.1
  · rw [hc, hheight]
    have heq : (circuitHeight γ h + 2 * a) - (parent.height + 2 * a) =
        circuitHeight γ h - parent.height := by ring
    rw [heq]
    exact hγ.2.1
  · intro z hz
    rw [hshift z]
    change h z + 2 * a = circuitHeight γ h'
    rw [hγ.2.2 z hz, hc]

lemma essentialChildGeometry_verticalShift_iff {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {γ : LoopGeometry v}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a) :
    EssentialChildGeometry γ parent' ↔ EssentialChildGeometry γ parent := by
  constructor
  · intro hγ
    have hback : ∀ z, h z = verticalHeightShift (-a) h' z := by
      intro z
      simp only [verticalHeightShift, hshift z]
      ring
    have hdback : parent.certificate.enclosed = parent'.certificate.enclosed :=
      hdomains.symm
    have hhback : parent.height = parent'.height + 2 * (-a) := by omega
    exact essentialChildGeometry_verticalShift hback hdback hhback hγ
  · exact essentialChildGeometry_verticalShift hshift hdomains hheight

private lemma essentialChildren_verticalShift {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {G : Finset (LoopGeometry v)}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a) :
    essentialChildren G parent' = essentialChildren G parent := by
  ext γ
  simp only [mem_essentialChildren]
  exact and_congr_right (fun _ => essentialChildGeometry_verticalShift_iff
    hshift hdomains hheight)

lemma outermostEssentialGeometry?_verticalShift {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {G : Finset (LoopGeometry v)}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a) :
    outermostEssentialGeometry? G parent' = outermostEssentialGeometry? G parent := by
  have hc := essentialChildren_verticalShift (G := G) hshift hdomains hheight
  simp only [outermostEssentialGeometry?, hc]

private lemma eligibleGeometryAtDomain_verticalShift_iff {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a) (D : Finset (ℤ × ℤ)) :
    EligibleGeometryAtDomain parent' D ↔ EligibleGeometryAtDomain parent D := by
  constructor
  · rintro ⟨γ, hγ, hdom⟩
    exact ⟨γ, (essentialChildGeometry_verticalShift_iff hshift hdomains hheight).mp hγ,
      hdom⟩
  · rintro ⟨γ, hγ, hdom⟩
    exact ⟨γ, (essentialChildGeometry_verticalShift_iff hshift hdomains hheight).mpr hγ,
      hdom⟩

private lemma essentialGeometryRepresentative?_verticalShift {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a) (D : Finset (ℤ × ℤ)) :
    essentialGeometryRepresentative? parent' D = essentialGeometryRepresentative? parent D := by
  have he : EligibleGeometryAtDomain parent' D = EligibleGeometryAtDomain parent D :=
    propext (eligibleGeometryAtDomain_verticalShift_iff hshift hdomains hheight D)
  unfold essentialGeometryRepresentative?
  apply dite_congr he
  · intro hD
    congr
    funext γ
    apply propext
    exact and_congr
      (essentialChildGeometry_verticalShift_iff hshift hdomains hheight) Iff.rfl
  · intro hD
    rfl

private lemma completeEssentialChildren_verticalShift {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a) :
    completeEssentialChildren parent' = completeEssentialChildren parent := by
  ext γ
  simp only [mem_completeEssentialChildren, hdomains,
    essentialGeometryRepresentative?_verticalShift hshift hdomains hheight]

lemma genuineOutermostEssentialGeometry?_verticalShift {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a) :
    genuineOutermostEssentialGeometry? parent' = genuineOutermostEssentialGeometry? parent := by
  unfold genuineOutermostEssentialGeometry?
  rw [completeEssentialChildren_verticalShift hshift hdomains hheight]
  exact outermostEssentialGeometry?_verticalShift hshift hdomains hheight

/-- Full recursive covariance of the source-strength essential trace. -/
theorem genuineEssentialTrace_verticalShift_covariance {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a) (fuel : ℕ) :
    (genuineEssentialTrace fuel parent').map
        (fun δ => (δ.certificate.circuit, δ.certificate.enclosed, δ.height)) =
      (genuineEssentialTrace fuel parent).map
        (fun δ => (δ.certificate.circuit, δ.certificate.enclosed, δ.height + 2 * a)) := by
  induction fuel generalizing h h' parent parent' with
  | zero => rfl
  | succ fuel ih =>
      have hselect := genuineOutermostEssentialGeometry?_verticalShift
        hshift hdomains hheight
      cases hnext : genuineOutermostEssentialGeometry? parent with
      | none =>
          have hnext' : genuineOutermostEssentialGeometry? parent' = none := by
            rw [hselect, hnext]
          rw [genuineEssentialTrace_eq_nil_of_none hnext,
            genuineEssentialTrace_eq_nil_of_none hnext']
          rfl
      | some γ =>
          have hnext' : genuineOutermostEssentialGeometry? parent' = some γ := by
            rw [hselect, hnext]
          rw [genuineEssentialTrace_eq_cons hnext,
            genuineEssentialTrace_eq_cons hnext']
          simp only [List.map_cons, List.cons.injEq]
          let hγ := genuineOutermostEssentialGeometry?_eligible hnext
          let hγ' := genuineOutermostEssentialGeometry?_eligible hnext'
          let child := EssentialLoopDatum.ofGeometry γ parent hγ
          let child' := EssentialLoopDatum.ofGeometry γ parent' hγ'
          have hc : circuitHeight γ h' = circuitHeight γ h + 2 * a := by
            change h' (γ.circuit.head γ.circuit_ne) = _
            rw [hshift]
            exact circuitHeight_verticalHeightShift γ h a
          have hchild_domains : child'.certificate.enclosed =
              child.certificate.enclosed := rfl
          have hchild_height : child'.height = child.height + 2 * a := hc
          refine ⟨Prod.ext rfl (Prod.ext rfl hc), ?_⟩
          exact ih hshift hchild_domains hchild_height

/-- Canonical-shift form: precisely the same selected domains and circuits,
with every recorded height shifted by `2*a`. -/
theorem genuineEssentialTrace_verticalShift {v : ℤ × ℤ} {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (a : ℤ) (fuel : ℕ) :
    (genuineEssentialTrace fuel (shiftEssentialLoopDatum parent a)).map
        (fun δ => (δ.certificate.circuit, δ.certificate.enclosed, δ.height)) =
      (genuineEssentialTrace fuel parent).map
        (fun δ => (δ.certificate.circuit, δ.certificate.enclosed, δ.height + 2 * a)) :=
  genuineEssentialTrace_verticalShift_covariance
    (fun _ => rfl) rfl rfl fuel

/-- The selected domain trace is literally unchanged by a vertical shift. -/
theorem genuineDomainTrace_verticalShift {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a) (fuel : ℕ) :
    genuineDomainTrace fuel parent' = genuineDomainTrace fuel parent := by
  have hc := congrArg
    (fun L : List (List (ℤ × ℤ) × Finset (ℤ × ℤ) × ℤ) =>
      L.map (fun p => p.2.1))
    (genuineEssentialTrace_verticalShift_covariance hshift hdomains hheight fuel)
  simpa [genuineDomainTrace, essentialDomains, List.map_map,
    Function.comp_def] using hc

/-- The recorded height sequence shifts pointwise by exactly `2*a`. -/
theorem genuineEssentialTrace_verticalShift_heights {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a) (fuel : ℕ) :
    (genuineEssentialTrace fuel parent').map (fun δ => δ.height) =
      (genuineEssentialTrace fuel parent).map (fun δ => δ.height + 2 * a) := by
  have hc := congrArg
    (fun L : List (List (ℤ × ℤ) × Finset (ℤ × ℤ) × ℤ) =>
      L.map (fun p => p.2.2))
    (genuineEssentialTrace_verticalShift_covariance hshift hdomains hheight fuel)
  simpa [List.map_map, Function.comp_def] using hc

/-- Every nearest-neighbour path between two essential circuits whose lower
heights differ by at least `26` visits an exact multiple-of-six level of the
sandwiched height.  This is the discrete intermediate-value fragment of
Corollary 4.2; it deliberately does not assert a surrounding diagonal loop. -/
theorem exists_modSix_on_path_between_essential_circuits {v : ℤ × ℤ}
    {lower middle upper : ℤ × ℤ → ℤ}
    (hs : TwentyBoundedSandwich lower middle upper) (hmiddle : IsHeight middle)
    (outer inner : EssentialLoopDatum lower v)
    {γ : List (ℤ × ℤ)} (hγ : γ.IsChain ColoringAdjacent) (hne : γ ≠ [])
    (houter : γ.head hne ∈ outer.certificate.circuit)
    (hinner : γ.getLast hne ∈ inner.certificate.circuit)
    (hgap : 26 ≤ |inner.height - outer.height|) :
    ∃ z ∈ γ, middle z % 6 = 0 := by
  have hb := TwentyBoundedSandwich.middle_le_lower_add_twenty hs
  have hx₀ : outer.height ≤ middle (γ.head hne) := by
    rw [← outer.exact_level _ houter]
    exact (hb _).1
  have hx₁ : middle (γ.head hne) ≤ outer.height + 20 := by
    calc
      middle (γ.head hne) ≤ lower (γ.head hne) + 20 := (hb _).2
      _ = outer.height + 20 := by rw [outer.exact_level _ houter]
  have hy₀ : inner.height ≤ middle (γ.getLast hne) := by
    rw [← inner.exact_level _ hinner]
    exact (hb _).1
  have hy₁ : middle (γ.getLast hne) ≤ inner.height + 20 := by
    calc
      middle (γ.getLast hne) ≤ lower (γ.getLast hne) + 20 := (hb _).2
      _ = inner.height + 20 := by rw [inner.exact_level _ hinner]
  obtain ⟨q, hq, hbetween⟩ := exists_six_multiple_of_twenty_gap hgap hx₀ hx₁ hy₀ hy₁
  obtain ⟨z, hz, hzq⟩ := exists_on_path_of_between hmiddle hγ hne hbetween
  exact ⟨z, hz, by rw [hzq]; exact hq⟩

end
end SquareIce.RaySpinka.Cor42Geometry
