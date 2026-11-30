import SquareIce.Probability.DKKLMSquareTrace
import Mathlib.Analysis.Normed.Module.Connected

set_option warningAsError true

/-!
# Regions enclosed by even diagonal circuits in a square

We embed the face centres in the plane and consider the closure of the
bounded components of the complement of the circuit, as in DKKLM,
Definition 14.2 and Lemma 16.5, arXiv:2603.06268v1.
-/

open SquareIce Environment InfiniteVolume

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

/-- The centre of the unit face whose southwest corner is `v`. -/
def squareIceFaceCentre (v : Lattice) : ℝ × ℝ :=
  ((v.1 : ℝ) + 1 / 2, (v.2 : ℝ) + 1 / 2)

/-- The union of the straight line segments between consecutive face centres. -/
def diagonalWalkTrace {V : Set Lattice} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) : Set (ℝ × ℝ) :=
  ⋃ i : Fin p.length, segment ℝ (squareIceFaceCentre (p.getVert i).1)
    (squareIceFaceCentre (p.getVert (i + 1)).1)

/-- The points of the complement that belong to a bounded connected component. -/
def boundedComplement (trace : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z ∈ traceᶜ | Bornology.IsBounded (connectedComponentIn traceᶜ z)}

theorem isClosed_diagonalWalkTrace {V : Set Lattice} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) : IsClosed (diagonalWalkTrace p) := by
  apply isClosed_iUnion_of_finite
  intro i
  rw [segment_eq_image']
  exact (isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).isClosed

private theorem not_mem_closure_boundedComplement_of_unbounded {trace : Set (ℝ × ℝ)}
    (hclosed : IsClosed trace) {z : ℝ × ℝ} (hz : z ∈ traceᶜ)
    (hunbounded : ¬ Bornology.IsBounded (connectedComponentIn traceᶜ z)) :
    z ∉ closure (boundedComplement trace) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hz
  have hzball : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hcomponent := Metric.isPreconnected_ball.subset_connectedComponentIn hzball hball
  intro h
  obtain ⟨y, hy, hybounded⟩ := mem_closure_iff.mp h (Metric.ball z r) Metric.isOpen_ball hzball
  exact hunbounded ((connectedComponentIn_eq (hcomponent hy)).symm ▸ hybounded.2)

/-- A complementary component is closed relative to the complement of
a closed planar trace. -/
theorem mem_connectedComponentIn_compl_of_mem_closure {trace : Set (ℝ × ℝ)}
    (hclosed : IsClosed trace) {r z : ℝ × ℝ}
    (hz : z ∈ closure (connectedComponentIn traceᶜ r)) (hnot : z ∉ trace) :
    z ∈ connectedComponentIn traceᶜ r := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hnot
  have hzball : z ∈ Metric.ball z ε := Metric.mem_ball_self hε
  have hcomponent := Metric.isPreconnected_ball.subset_connectedComponentIn hzball hball
  obtain ⟨y, hy, hyr⟩ := mem_closure_iff.mp hz (Metric.ball z ε) Metric.isOpen_ball hzball
  rw [connectedComponentIn_eq hyr, ← connectedComponentIn_eq (hcomponent hy)]
  exact mem_connectedComponentIn hnot

private theorem not_mem_closure_boundedComplement_of_extremal_projection {trace : Set (ℝ × ℝ)}
    (hclosed : IsClosed trace) (f : (ℝ × ℝ) →L[ℝ] ℝ)
    (d z : ℝ × ℝ) (hd : f d = 1) (hz : z ∈ traceᶜ)
    (hle : ∀ y ∈ trace, f y ≤ f z) :
    z ∉ closure (boundedComplement trace) := by
  let R : Set (ℝ × ℝ) := (fun t : ℝ => z + t • d) '' Set.Ici 0
  have hzR : z ∈ R := ⟨0, Set.mem_Ici.mpr le_rfl, by simp⟩
  have hconn : IsPreconnected R :=
    isPreconnected_Ici.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hR : R ⊆ traceᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hy
    have h := hle _ hy
    simp only [map_add, map_smul, hd, smul_eq_mul, mul_one] at h
    have ht₀ : t = 0 := le_antisymm (by linarith) ht
    exact hz (by simpa [ht₀] using hy)
  refine not_mem_closure_boundedComplement_of_unbounded hclosed hz fun hb => ?_
  have hbR : Bornology.IsBounded R := hb.subset (hconn.subset_connectedComponentIn hzR hR)
  have hproj : Set.Ici (f z) ⊆ f '' R := by
    intro s hs
    refine ⟨z + (s - f z) • d, ⟨s - f z, Set.mem_Ici.mpr (sub_nonneg.mpr hs), rfl⟩, ?_⟩
    simp [hd, smul_eq_mul]
  exact not_bddAbove_Ici _ ((f.lipschitz.isBounded_image hbR).subset hproj).bddAbove

theorem squareIceFaceCentre_injective : Function.Injective squareIceFaceCentre := by
  intro u v h
  apply Prod.ext
  · have h₁ := congrArg Prod.fst h
    simp only [squareIceFaceCentre, add_left_inj] at h₁
    exact_mod_cast h₁
  · have h₂ := congrArg Prod.snd h
    simp only [squareIceFaceCentre, add_left_inj] at h₂
    exact_mod_cast h₂

private theorem faceCentre_mem_segment_iff (u v z : Lattice) (h : |v.1 - u.1| = 1) :
    squareIceFaceCentre z ∈ segment ℝ (squareIceFaceCentre u) (squareIceFaceCentre v) ↔
      z = u ∨ z = v := by
  constructor
  · rw [segment_eq_image']
    rintro ⟨t, ht, hz⟩
    have hreal :
        (z.1 : ℝ) = u.1 + t * ((v.1 : ℝ) - u.1) := by
      have he := congrArg Prod.fst hz
      change (u.1 : ℝ) + 1 / 2 + t * ((v.1 : ℝ) + 1 / 2 - ((u.1 : ℝ) + 1 / 2)) =
        (z.1 : ℝ) + 1 / 2 at he
      linarith [show (v.1 : ℝ) + 1 / 2 - ((u.1 : ℝ) + 1 / 2) = v.1 - u.1 by ring]
    have ht₀ : 0 ≤ t := ht.1
    have ht₁ : t ≤ 1 := ht.2
    have htv : t = 0 ∨ t = 1 := by
      rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at h
      rcases h with hp | hn
      · have hp' : (v.1 : ℝ) - u.1 = 1 := by exact_mod_cast hp
        rw [hp'] at hreal
        have h₀ : u.1 ≤ z.1 := by exact_mod_cast (show (u.1 : ℝ) ≤ z.1 by linarith)
        have h₁ : z.1 ≤ u.1 + 1 := by
          exact_mod_cast (show (z.1 : ℝ) ≤ (u.1 : ℝ) + 1 by linarith)
        have h' : z.1 = u.1 ∨ z.1 = u.1 + 1 := by omega
        rcases h' with he | he
        · exact Or.inl (by rw [he] at hreal; linarith)
        · exact Or.inr (by rw [he, Int.cast_add, Int.cast_one] at hreal; linarith)
      · have hn' : (v.1 : ℝ) - u.1 = -1 := by exact_mod_cast hn
        rw [hn'] at hreal
        have h₀ : u.1 - 1 ≤ z.1 := by
          exact_mod_cast (show (u.1 : ℝ) - 1 ≤ z.1 by linarith)
        have h₁ : z.1 ≤ u.1 := by exact_mod_cast (show (z.1 : ℝ) ≤ u.1 by linarith)
        have h' : z.1 = u.1 ∨ z.1 = u.1 - 1 := by omega
        rcases h' with he | he
        · exact Or.inl (by rw [he] at hreal; linarith)
        · exact Or.inr (by rw [he, Int.cast_sub, Int.cast_one] at hreal; linarith)
    rcases htv with rfl | rfl
    · exact Or.inl (squareIceFaceCentre_injective (by simpa using hz.symm))
    · exact Or.inr (squareIceFaceCentre_injective (by simpa using hz.symm))
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- The only face centres on a nonempty diagonal walk are its vertices. -/
theorem faceCentre_mem_diagonalWalkTrace_iff {V : Set Lattice} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : 0 < p.length)
    (hDiag : ∀ (w w' : V), G.Adj w w' → |w'.1.1 - w.1.1| = 1)
    (z : Lattice) :
    squareIceFaceCentre z ∈ diagonalWalkTrace p ↔ ∃ w ∈ p.support, w.1 = z := by
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rcases (faceCentre_mem_segment_iff _ _ z (hDiag _ _ (p.adj_getVert_succ i.isLt))).mp hi with he | he
    · exact ⟨p.getVert i, p.getVert_mem_support _, he.symm⟩
    · exact ⟨p.getVert (i + 1), p.getVert_mem_support _, he.symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi, hbound⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
    apply Set.mem_iUnion.mpr
    rcases lt_or_eq_of_le hbound with hlt | rfl
    · exact ⟨⟨i, hlt⟩, hi ▸ left_mem_segment ℝ (squareIceFaceCentre (p.getVert i).1) _⟩
    · let j : Fin p.length := ⟨p.length - 1, by omega⟩
      have hj : (j : ℕ) + 1 = p.length := by dsimp [j]; omega
      refine ⟨j, ?_⟩
      rw [hj, hi]
      exact right_mem_segment ℝ _ _

private theorem projection_le_and_ne_of_mem_diagonalWalkTrace {V : Set Lattice}
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (f : (ℝ × ℝ) →L[ℝ] ℝ) (z : Lattice)
    (hne : ∀ w ∈ p.support, w.1 ≠ z)
    (hle : ∀ w ∈ p.support, f (squareIceFaceCentre w.1) ≤ f (squareIceFaceCentre z))
    (hdistinct : ∀ w w', G.Adj w w' →
      f (squareIceFaceCentre w.1) ≠ f (squareIceFaceCentre w'.1)) :
    ∀ y ∈ diagonalWalkTrace p, f y ≤ f (squareIceFaceCentre z) ∧ y ≠ squareIceFaceCentre z := by
  intro y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  rw [segment_eq_image ℝ] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  have hleft := hle _ (p.getVert_mem_support i)
  have hright := hle _ (p.getVert_mem_support (i + 1))
  rcases eq_or_lt_of_le ht.1 with ht₀ | ht₀
  · simpa [← ht₀] using
      And.intro hleft (squareIceFaceCentre_injective.ne (hne _ (p.getVert_mem_support i)))
  rcases eq_or_lt_of_le ht.2 with ht₁ | ht₁
  · simpa [ht₁] using
      And.intro hright (squareIceFaceCentre_injective.ne (hne _ (p.getVert_mem_support (i + 1))))
  have hadj := hdistinct _ _ (p.adj_getVert_succ i.isLt)
  have hstrict : f ((1 - t) • squareIceFaceCentre (p.getVert i).1 +
      t • squareIceFaceCentre (p.getVert (i + 1)).1) < f (squareIceFaceCentre z) := by
    simp only [map_add, map_smul, smul_eq_mul]
    rcases lt_or_gt_of_ne hadj with hlt | hgt
    · have h := (mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr (hlt.trans_le hright)))
      have h' := mul_nonneg ht₀.le (sub_nonneg.mpr hright)
      nlinarith
    · have h := mul_nonneg (sub_nonneg.mpr ht₁.le) (sub_nonneg.mpr hleft)
      have h' := mul_pos ht₀ (sub_pos.mpr (hgt.trans_le hleft))
      nlinarith
  exact ⟨hstrict.le, fun h => hstrict.ne (congrArg f h)⟩

private theorem not_mem_closure_boundedComplement_diagonalWalkTrace_of_projection
    {V : Set Lattice} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (f : (ℝ × ℝ) →L[ℝ] ℝ) (d : ℝ × ℝ) (z : Lattice) (hd : f d = 1)
    (hne : ∀ w ∈ p.support, w.1 ≠ z)
    (hle : ∀ w ∈ p.support, f (squareIceFaceCentre w.1) ≤ f (squareIceFaceCentre z))
    (hdistinct : ∀ w w', G.Adj w w' →
      f (squareIceFaceCentre w.1) ≠ f (squareIceFaceCentre w'.1)) :
    squareIceFaceCentre z ∉ closure (boundedComplement (diagonalWalkTrace p)) := by
  have h := projection_le_and_ne_of_mem_diagonalWalkTrace p f z hne hle hdistinct
  exact not_mem_closure_boundedComplement_of_extremal_projection
    (isClosed_diagonalWalkTrace p) f d _ hd
    (fun hz => (h _ hz).2 rfl) (fun y hy => (h y hy).1)

/-- Every face centre in the closure of the bounded region of an even
diagonal cycle in the outer square belongs to the proposed domain. -/
theorem mem_squareEvenDomainFaces_of_faceCentre_mem_closure (a m : ℤ) (hm : 0 ≤ m)
    {V : Set Lattice} (hV : V ⊆ squareFaces (a - 1) (m + 2))
    (hEven : ∀ v ∈ V, EvenVertex v) (G : SimpleGraph V)
    (hDiag : ∀ (u v : V), G.Adj u v →
      |v.1.1 - u.1.1| = 1 ∧ |v.1.2 - u.1.2| = 1)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) {z : Lattice}
    (hz : squareIceFaceCentre z ∈ closure (boundedComplement (diagonalWalkTrace p))) :
    z ∈ squareEvenDomainFaces a m := by
  by_contra hnot
  have hne : ∀ w ∈ p.support, w.1 ≠ z := by
    intro w hw he
    exact hnot (he ▸ mem_squareEvenDomainFaces_of_mem_diagonalCycle a m hm hV hEven G hDiag hp hw)
  have houter (w : V) :
      a - 1 ≤ w.1.1 ∧ w.1.1 ≤ a + m + 1 ∧ a - 1 ≤ w.1.2 ∧ w.1.2 ≤ a + m + 1 := by
    have h := hV w.2
    simp only [squareFaces, Set.mem_ofPred_eq] at h
    omega
  have hx (u w : V) (huv : G.Adj u w) : u.1.1 ≠ w.1.1 := by
    intro he
    simpa [he] using (hDiag u w huv).1
  have hy (u w : V) (huv : G.Adj u w) : u.1.2 ≠ w.1.2 := by
    intro he
    simpa [he] using (hDiag u w huv).2
  have hside : z.1 ≤ a - 1 ∨ a + m + 1 ≤ z.1 ∨ z.2 ≤ a - 1 ∨ a + m + 1 ≤ z.2 := by
    have hi : z ∉ squareFaces a m := fun h => hnot (Or.inl h)
    simp only [squareFaces, Set.mem_ofPred_eq] at hi
    omega
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := ContinuousLinearMap.snd ℝ ℝ ℝ
  rcases hside with hl | hr | hb | ht
  · refine not_mem_closure_boundedComplement_diagonalWalkTrace_of_projection p
      (-f) (-1, 0) z (by simp [f]) hne (fun w _ => ?_) (fun u w huw => ?_) hz
    · have h : (z.1 : ℝ) ≤ w.1.1 := by exact_mod_cast hl.trans (houter w).1
      simp [f, squareIceFaceCentre]
      linarith
    · have h : (u.1.1 : ℝ) ≠ w.1.1 := by exact_mod_cast hx u w huw
      simpa [f, squareIceFaceCentre] using h
  · refine not_mem_closure_boundedComplement_diagonalWalkTrace_of_projection p
      f (1, 0) z (by simp [f]) hne (fun w _ => ?_) (fun u w huw => ?_) hz
    · have h : (w.1.1 : ℝ) ≤ z.1 := by exact_mod_cast (houter w).2.1.trans hr
      simpa [f, squareIceFaceCentre] using h
    · have h : (u.1.1 : ℝ) ≠ w.1.1 := by exact_mod_cast hx u w huw
      simpa [f, squareIceFaceCentre] using h
  · refine not_mem_closure_boundedComplement_diagonalWalkTrace_of_projection p
      (-g) (0, -1) z (by simp [g]) hne (fun w _ => ?_) (fun u w huw => ?_) hz
    · have h : (z.2 : ℝ) ≤ w.1.2 := by exact_mod_cast hb.trans (houter w).2.2.1
      simp [g, squareIceFaceCentre]
      linarith
    · have h : (u.1.2 : ℝ) ≠ w.1.2 := by exact_mod_cast hy u w huw
      simpa [g, squareIceFaceCentre] using h
  · refine not_mem_closure_boundedComplement_diagonalWalkTrace_of_projection p
      g (0, 1) z (by simp [g]) hne (fun w _ => ?_) (fun u w huw => ?_) hz
    · have h : (w.1.2 : ℝ) ≤ z.2 := by exact_mod_cast (houter w).2.2.2.trans ht
      simpa [g, squareIceFaceCentre] using h
    · have h : (u.1.2 : ℝ) ≠ w.1.2 := by exact_mod_cast hy u w huw
      simpa [g, squareIceFaceCentre] using h

/-- The geometric upper inclusion at the physical radius in DKKLM Lemma 16.5. -/
theorem dkklmSquare_mem_domain_of_faceCentre_mem_region (n : ℕ)
    {V : Set Lattice}
    (hV : ∀ w ∈ V, |(squareIceFaceCentre w).1| ≤ 2 * (n : ℝ) + 2 ∧
      |(squareIceFaceCentre w).2| ≤ 2 * (n : ℝ) + 2)
    (hEven : ∀ w ∈ V, RaySpinka.EvenVertex w) (G : SimpleGraph V)
    (hDiag : ∀ (u v : V), G.Adj u v →
      |v.1.1 - u.1.1| = 1 ∧ |v.1.2 - u.1.2| = 1)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) {z : Lattice}
    (hz : squareIceFaceCentre z ∈ diagonalWalkTrace p ∪
      closure (boundedComplement (diagonalWalkTrace p))) :
    z ∈ squareEvenDomainFaces (-(2 * (n : ℤ) + 1)) (4 * (n : ℤ) + 1) := by
  let a : ℤ := -(2 * (n : ℤ) + 1)
  let m : ℤ := 4 * (n : ℤ) + 1
  have houter : V ⊆ squareFaces (a - 1) (m + 2) := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := hV w hw
    obtain ⟨hxl, hxu⟩ := abs_le.mp h₁
    obtain ⟨hyl, hyu⟩ := abs_le.mp h₂
    dsimp [squareIceFaceCentre] at hxl hxu hyl hyu
    have hx₁ : -(2 * (n : ℤ) + 3) < w.1 := by
      exact_mod_cast (show -(2 * (n : ℝ) + 3) < (w.1 : ℝ) by linarith)
    have hx₂ : w.1 < 2 * (n : ℤ) + 2 := by
      exact_mod_cast (show (w.1 : ℝ) < 2 * (n : ℝ) + 2 by linarith)
    have hy₁ : -(2 * (n : ℤ) + 3) < w.2 := by
      exact_mod_cast (show -(2 * (n : ℝ) + 3) < (w.2 : ℝ) by linarith)
    have hy₂ : w.2 < 2 * (n : ℤ) + 2 := by
      exact_mod_cast (show (w.2 : ℝ) < 2 * (n : ℝ) + 2 by linarith)
    simp only [squareFaces, Set.mem_ofPred_eq, a, m]
    omega
  have hm : 0 ≤ m := by dsimp [m]; omega
  rcases hz with hz | hz
  · obtain ⟨w, hw, rfl⟩ := (faceCentre_mem_diagonalWalkTrace_iff p
      (by have := hp.three_le_length; omega) (fun u u' h => (hDiag u u' h).1) z).mp hz
    exact mem_squareEvenDomainFaces_of_mem_diagonalCycle a m hm houter hEven G hDiag hp hw
  · exact mem_squareEvenDomainFaces_of_faceCentre_mem_closure a m hm houter hEven G hDiag hp hz

private theorem exists_walk_support_eq_of_isChain {V : Type*} (G : SimpleGraph V)
    (u : V) (l : List V) (h : (u :: l).IsChain G.Adj) :
    ∃ (v : V) (p : G.Walk u v), p.support = u :: l := by
  induction l generalizing u with
  | nil => exact ⟨u, .nil, rfl⟩
  | cons w l ih =>
    obtain ⟨huw, hl⟩ := List.isChain_cons_cons.mp h
    obtain ⟨v, p, hp⟩ := ih w hl
    exact ⟨v, .cons huw p, by rw [SimpleGraph.Walk.support_cons, hp]⟩

/-- Diagonal unit steps on the even boundary of the enlarged square. -/
def squareEvenBoundaryDiagonalGraph (a m : ℤ) : SimpleGraph (squareEvenBoundary a m) where
  Adj u v := |v.1.1 - u.1.1| = 1 ∧ |v.1.2 - u.1.2| = 1
  symm := ⟨by
    intro u v h
    exact ⟨(abs_sub_comm ..).trans h.1, (abs_sub_comm ..).trans h.2⟩⟩
  loopless := ⟨by intro u h; simpa using h.1⟩

/-- The enumerated boundary is a simple cycle in the diagonal graph. -/
theorem exists_squareEvenBoundaryDiagonalCycle (a : ℤ) (m : ℕ) (hm : Odd m) :
    ∃ (u : squareEvenBoundary a (m : ℤ))
      (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u),
      p.IsCycle ∧ p.support.map Subtype.val = squareEvenBoundaryWalk a m := by
  let G := squareEvenBoundaryDiagonalGraph a (m : ℤ)
  let l := (squareEvenBoundaryWalk a m).attach.map
    (fun w => (⟨w.1, (mem_squareEvenBoundaryWalk_iff a m hm w.1).mp w.2⟩ :
      squareEvenBoundary a (m : ℤ)))
  have hl : l.map Subtype.val = squareEvenBoundaryWalk a m := by
    simp only [l, List.map_map, Function.comp_def]
    exact List.attach_map_subtype_val _
  have hend := squareEvenBoundaryWalk_endpoints a m hm
  have hchain : l.IsChain G.Adj := by
    have h := squareEvenBoundaryWalk_isChain a m hm
    rw [← hl, List.isChain_map] at h
    exact h
  cases he : l with
  | nil =>
    simp only [he, List.map_nil] at hl
    rw [← hl] at hend
    simp at hend
  | cons u l' =>
    obtain ⟨v, p, hp⟩ := exists_walk_support_eq_of_isChain G u l' (he ▸ hchain)
    have hlist : p.support.map Subtype.val = squareEvenBoundaryWalk a m :=
      congrArg (List.map Subtype.val) (hp.trans he.symm) |>.trans hl
    have heq : u = v := by
      have hfirst := congrArg List.head? hlist
      have hlast := congrArg List.getLast? hlist
      simp only [List.head?_map, List.head?_eq_some_head p.support_ne_nil, p.head_support,
        Option.map_some, hend.1, Option.some.injEq] at hfirst
      simp only [List.getLast?_map, List.getLast?_eq_some_getLast p.support_ne_nil,
        p.getLast_support, Option.map_some, hend.2, Option.some.injEq] at hlast
      exact Subtype.ext (hfirst.trans hlast.symm)
    subst v
    have hlength := congrArg List.length hlist
    simp only [List.length_map, p.length_support, squareEvenBoundaryWalk, List.length_range] at hlength
    have hmpos : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
    have hpos : 0 < p.length := by omega
    have hnodup : p.support.dropLast.Nodup := by
      apply List.Nodup.of_map (f := Subtype.val)
      rw [List.map_dropLast, hlist]
      exact squareEvenBoundaryWalk_nodup_dropLast a m hm
    have hn : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr hpos
    refine ⟨u, p, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, hlist⟩
    rw [p.tail.isPath_def, p.support_tail_of_not_nil hn, ← p.nodup_tail_support_reverse]
    simpa only [p.support_reverse, List.tail_reverse, List.nodup_reverse] using hnodup

/-- The canonical diagonal trace contains exactly the even boundary face centres. -/
theorem exists_squareEvenBoundaryDiagonalTrace (a : ℤ) (m : ℕ) (hm : Odd m) :
    ∃ (u : squareEvenBoundary a (m : ℤ))
      (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u),
      p.IsCycle ∧ (∀ z : Lattice, squareIceFaceCentre z ∈ diagonalWalkTrace p ↔
        z ∈ squareEvenBoundary a (m : ℤ)) := by
  obtain ⟨u, p, hp, hsupport⟩ := exists_squareEvenBoundaryDiagonalCycle a m hm
  refine ⟨u, p, hp, fun z => ?_⟩
  rw [faceCentre_mem_diagonalWalkTrace_iff p (by have := hp.three_le_length; omega)
      (fun _ _ h => h.1), ← mem_squareEvenBoundaryWalk_iff a m hm z, ← hsupport,
    List.mem_map]

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
