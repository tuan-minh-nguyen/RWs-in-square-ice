import SquareIce.TorusLimit.PlanarOddComponent

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Filter Topology
namespace SquareIce.TorusLimit
open InfiniteVolume

/-- The affine parameter evaluates L1 distance from a segment to its right
endpoint. -/
lemma l1Dist_segment_right (q c : ℝ × ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    l1Dist ((1 - t) • q + t • c) c = (1 - t) * l1Dist q c := by
  unfold l1Dist
  have hx : (((1 - t) • q + t • c).1 - c.1) = (1 - t) * (q.1 - c.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring_nf
  have hy : (((1 - t) • q + t • c).2 - c.2) = (1 - t) * (q.2 - c.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring_nf
  rw [hx, hy, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht' := ht.1
  ring_nf

/-- Agreement edges lie on even diagonal coordinate lines. -/
lemma real_even_line_of_mem_embeddedAgreementEdges {h : Lattice → ℤ} {p : ℝ × ℝ}
    (hp : p ∈ embeddedAgreementEdges h) :
    (∃ k : ℤ, p.1 + p.2 = 2 * (k : ℝ)) ∨
      (∃ k : ℤ, p.1 - p.2 = 2 * (k : ℝ)) := by
  obtain ⟨u, z, hdiag, hseg⟩ := hp
  obtain ⟨k, hk⟩ := hdiag.2.1
  have hsum : (u.1 : ℝ) + u.2 = 2 * (k : ℝ) := by
    exact_mod_cast (show u.1 + u.2 = 2 * k by omega)
  have hsub : (u.1 : ℝ) - u.2 = 2 * ((k - u.2 : ℤ) : ℝ) := by
    exact_mod_cast (show u.1 - u.2 = 2 * (k - u.2) by omega)
  rw [segment_eq_image] at hseg
  obtain ⟨t, _, heq⟩ := hseg
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  simp only [Pick.toReal, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hx hy
  have hsameSum (he : (z.1 : ℝ) + z.2 = (u.1 : ℝ) + u.2) :
      p.1 + p.2 = 2 * (k : ℝ) := by
    calc
      _ = (1 - t) * ((u.1 : ℝ) + u.2) + t * ((z.1 : ℝ) + z.2) := by
        rw [← hx, ← hy]
        ring_nf
      _ = _ := by rw [he, hsum]; ring_nf
  have hsameSub (he : (z.1 : ℝ) - z.2 = (u.1 : ℝ) - u.2) :
      p.1 - p.2 = 2 * ((k - u.2 : ℤ) : ℝ) := by
    calc
      _ = (1 - t) * ((u.1 : ℝ) - u.2) + t * ((z.1 : ℝ) - z.2) := by
        rw [← hx, ← hy]
        ring_nf
      _ = _ := by rw [he, hsub]; ring_nf
  rcases diagonalAdjacent_iff_coords.mp hdiag.1 with hz | hz | hz | hz
  · exact Or.inr ⟨k - u.2, hsameSub (by rw [hz.1, hz.2]; push_cast; ring_nf)⟩
  · exact Or.inr ⟨k - u.2, hsameSub (by rw [hz.1, hz.2]; push_cast; ring_nf)⟩
  · exact Or.inl ⟨k, hsameSum (by rw [hz.1, hz.2]; push_cast; ring_nf)⟩
  · exact Or.inl ⟨k, hsameSum (by rw [hz.1, hz.2]; push_cast; ring_nf)⟩

/-- No point of an open odd-face diamond is an embedded agreement-edge point. -/
lemma notMem_embeddedAgreementEdges_of_l1Dist_lt
    {h : Lattice → ℤ} {v : Lattice} (hvodd : OddFace v) {p : ℝ × ℝ}
    (hp : l1Dist p (Pick.toReal v) < 1) : p ∉ embeddedAgreementEdges h := by
  intro hmem
  obtain ⟨u, z, ha, hseg⟩ := hmem
  have hlines := real_even_line_of_mem_embeddedAgreementEdges (p := p) ⟨u, z, ha, hseg⟩
  have hdist : max |(p.1 - (Pick.toReal v).1) + (p.2 - (Pick.toReal v).2)|
      |(p.1 - (Pick.toReal v).1) - (p.2 - (Pick.toReal v).2)| < 1 := by
    rw [← abs_add_abs_eq_max]
    exact hp
  obtain ⟨a, ha'⟩ := hvodd
  have hsum : p.1 + p.2 = (v.1 : ℝ) + v.2 + ((p.1 - (Pick.toReal v).1) +
      (p.2 - (Pick.toReal v).2)) := by
    simp only [Pick.toReal]
    ring_nf
  have hsub : p.1 - p.2 = (v.1 : ℝ) - v.2 + ((p.1 - (Pick.toReal v).1) -
      (p.2 - (Pick.toReal v).2)) := by
    simp only [Pick.toReal]
    ring_nf
  have haR : (v.1 : ℝ) + v.2 = 2 * (a : ℝ) + 1 := by exact_mod_cast ha'
  rcases hlines with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hs' : |(p.1 - (Pick.toReal v).1) + (p.2 - (Pick.toReal v).2)| < 1 :=
      (max_lt_iff.mp hdist).1
    have heq : (2 * (k - a) - 1 : ℤ) =
        (p.1 - (Pick.toReal v).1) + (p.2 - (Pick.toReal v).2) := by
      push_cast
      rw [hk, haR] at hsum
      linarith
    have hone : (1 : ℝ) ≤ |((2 * (k - a) - 1 : ℤ) : ℝ)| := by
      have hi : 1 ≤ |2 * (k - a) - 1| := by
        rcases abs_cases (2 * (k - a) - 1) with ho | ho <;> omega
      exact_mod_cast hi
    rw [heq] at hone
    exact (not_lt_of_ge hone) hs'
  · have hs' : |(p.1 - (Pick.toReal v).1) - (p.2 - (Pick.toReal v).2)| < 1 :=
      (max_lt_iff.mp hdist).2
    have haRd : (v.1 : ℝ) - v.2 = 2 * ((a - v.2 : ℤ) : ℝ) + 1 := by
      exact_mod_cast (show v.1 - v.2 = 2 * (a - v.2) + 1 by omega)
    have heq : (2 * (k - (a - v.2)) - 1 : ℤ) =
        (p.1 - (Pick.toReal v).1) - (p.2 - (Pick.toReal v).2) := by
      push_cast
      rw [hk, haRd] at hsub
      linarith
    have hone : (1 : ℝ) ≤ |((2 * (k - (a - v.2)) - 1 : ℤ) : ℝ)| := by
      have hi : 1 ≤ |2 * (k - (a - v.2)) - 1| := by
        rcases abs_cases (2 * (k - (a - v.2)) - 1) with ho | ho <;> omega
      exact_mod_cast hi
    rw [heq] at hone
    exact (not_lt_of_ge hone) hs'

/-- Any point of the open diamond belongs to the planar component containing
its odd centre. -/
lemma planarComponent_of_l1Dist_lt {h : Lattice → ℤ} {seed v : Lattice}
    (hs : OddFace seed) (hvodd : OddFace v)
    (hv : v ∈ complementComponent h seed) {p : ℝ × ℝ}
    (hp : l1Dist p (Pick.toReal v) < 1) :
    p ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) := by
  have hcenter : Pick.toReal v ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal seed) := toReal_mem_planarComponent_of_mem_complementComponent hs hv
  have hsub : segment ℝ p (Pick.toReal v) ⊆ (embeddedAgreementEdges h)ᶜ := by
    intro q hq
    rw [segment_eq_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    apply notMem_embeddedAgreementEdges_of_l1Dist_lt hvodd
    rw [l1Dist_segment_right _ _ ht]
    have hnonneg : 0 ≤ l1Dist p (Pick.toReal v) := by
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hp.le)]
  have hsegC := (convex_segment _ _).isPreconnected.subset_connectedComponentIn
    (right_mem_segment ℝ p (Pick.toReal v)) hsub
  rw [← connectedComponentIn_eq hcenter] at hsegC
  exact hsegC (left_mem_segment ℝ _ _)

/-- Every point off `Xi` in a closed diamond is in the same planar component
as the odd centre. -/
lemma planarComponent_of_mem_closedOddDiamond {h : Lattice → ℤ} {seed v : Lattice}
    (hs : OddFace seed) (hvodd : OddFace v)
    (hv : v ∈ complementComponent h seed) {p : ℝ × ℝ}
    (hpXi : p ∉ embeddedAgreementEdges h) (hp : p ∈ closedOddDiamond v) :
    p ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) := by
  have hsub : segment ℝ p (Pick.toReal v) ⊆ (embeddedAgreementEdges h)ᶜ := by
    intro q hq
    rw [segment_eq_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    by_cases ht0 : t = 0
    · subst t
      simpa using hpXi
    by_cases ht1 : t = 1
    · subst t
      simpa using notMem_embeddedAgreementEdges_of_l1Dist_lt hvodd (by
        simp [l1Dist])
    have hopen : l1Dist ((1 - t) • p + t • Pick.toReal v) (Pick.toReal v) < 1 := by
      rw [l1Dist_segment_right _ _ ht]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht' : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hnonneg : 0 ≤ l1Dist p (Pick.toReal v) :=
        add_nonneg (abs_nonneg _) (abs_nonneg _)
      change l1Dist p (Pick.toReal v) ≤ 1 at hp
      calc
        (1 - t) * l1Dist p (Pick.toReal v) ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2)
        _ < 1 := by nlinarith
    exact notMem_embeddedAgreementEdges_of_l1Dist_lt hvodd hopen
  have hcenter : Pick.toReal v ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal seed) := toReal_mem_planarComponent_of_mem_complementComponent hs hv
  have hsegC := (convex_segment _ _).isPreconnected.subset_connectedComponentIn
    (right_mem_segment ℝ p (Pick.toReal v)) hsub
  rw [← connectedComponentIn_eq hcenter] at hsegC
  exact hsegC (left_mem_segment ℝ _ _)


/-- The midpoint of the northeast interface edge. -/
noncomputable def interfaceMidpoint (v : Lattice) : ℝ × ℝ :=
  ((v.1 : ℝ) + 1 / 2, (v.2 : ℝ) + 1 / 2)

lemma interfaceMidpoint_mem_diamond (v : Lattice) :
    interfaceMidpoint v ∈ closedOddDiamond v := by
  norm_num [interfaceMidpoint, closedOddDiamond, l1Dist, Pick.toReal,
    abs_of_nonneg, abs_of_nonpos]

lemma interfaceMidpoint_mem_northeastDiamond (v : Lattice) :
    interfaceMidpoint v ∈ closedOddDiamond (v + (1, 1)) := by
  norm_num [interfaceMidpoint, closedOddDiamond, l1Dist, Pick.toReal,
    abs_of_nonneg, abs_of_nonpos]

/-- Exactly the two side diamonds contain the northeast interface midpoint. -/
theorem oddDiamond_interfaceMidpoint_eq_or_eq {v a : Lattice} (hvodd : OddFace v)
    (haodd : OddFace a) (ha : interfaceMidpoint v ∈ closedOddDiamond a) :
    a = v ∨ a = v + (1, 1) := by
  have ht := l1Dist_triangle (Pick.toReal v) (interfaceMidpoint v) (Pick.toReal a)
  rw [l1Dist_comm (Pick.toReal v) (interfaceMidpoint v)] at ht
  have hv := interfaceMidpoint_mem_diamond v
  have hva : l1Dist (interfaceMidpoint v) (Pick.toReal a) ≤ 1 := ha
  have hvc : l1Dist (interfaceMidpoint v) (Pick.toReal v) ≤ 1 := hv
  have hcenter : l1Dist (Pick.toReal v) (Pick.toReal a) ≤ 2 := by linarith
  rw [l1Dist_toReal_eq_abs_add_abs] at hcenter
  have hcenter' : |v.1 - a.1| + |v.2 - a.2| ≤ 2 := by exact_mod_cast hcenter
  rw [abs_sub_comm v.1 a.1, abs_sub_comm v.2 a.2] at hcenter'
  obtain ⟨k, hk⟩ := hvodd
  obtain ⟨j, hj⟩ := haodd
  have hshape :
      (a.1 = v.1 ∧ a.2 = v.2) ∨
      (a.1 = v.1 + 1 ∧ a.2 = v.2 + 1) ∨
      (a.1 = v.1 - 1 ∧ a.2 = v.2 - 1) ∨
      (a.1 = v.1 + 1 ∧ a.2 = v.2 - 1) ∨
      (a.1 = v.1 - 1 ∧ a.2 = v.2 + 1) ∨
      (a.1 = v.1 + 2 ∧ a.2 = v.2) ∨
      (a.1 = v.1 - 2 ∧ a.2 = v.2) ∨
      (a.1 = v.1 ∧ a.2 = v.2 + 2) ∨
      (a.1 = v.1 ∧ a.2 = v.2 - 2) := by
    have hpar : Even (v.1 + v.2 - (a.1 + a.2)) := ⟨k - j, by omega⟩
    obtain ⟨c, hc⟩ := hpar
    rcases abs_cases (a.1 - v.1) with hx | hx <;>
      rcases abs_cases (a.2 - v.2) with hy | hy <;>
      simp only [hx, hy] at hcenter' <;> omega
  rcases hshape with he | hne | hsw | hse | hnw | he | hw | hn | hs
  · exact Or.inl (Prod.ext he.1 he.2)
  · exact Or.inr (Prod.ext hne.1 hne.2)
  · exfalso
    norm_num [interfaceMidpoint, closedOddDiamond, l1Dist, Pick.toReal,
      hsw.1, hsw.2] at ha
  · exfalso
    norm_num [interfaceMidpoint, closedOddDiamond, l1Dist, Pick.toReal,
      hse.1, hse.2] at ha
  · exfalso
    norm_num [interfaceMidpoint, closedOddDiamond, l1Dist, Pick.toReal,
      hnw.1, hnw.2] at ha
  · exfalso
    norm_num [interfaceMidpoint, closedOddDiamond, l1Dist, Pick.toReal,
      he.1, he.2] at ha
  · exfalso
    norm_num [interfaceMidpoint, closedOddDiamond, l1Dist, Pick.toReal,
      hw.1, hw.2] at ha
  · exfalso
    norm_num [interfaceMidpoint, closedOddDiamond, l1Dist, Pick.toReal,
      hn.1, hn.2] at ha
  · exfalso
    norm_num [interfaceMidpoint, closedOddDiamond, l1Dist, Pick.toReal,
      hs.1, hs.2] at ha


/-- An odd centre belongs to the same planar component as any point of its
closed diamond which is already in that component. -/
lemma oddCenter_mem_planarComponent_of_mem_diamond
    {h : Lattice → ℤ} {seed a : Lattice} (haodd : OddFace a) {q : ℝ × ℝ}
    (hqC : q ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ q)
    (hqSeed : q ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed))
    (hqXi : q ∉ embeddedAgreementEdges h) (hqD : q ∈ closedOddDiamond a) :
    Pick.toReal a ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) := by
  have hsub : segment ℝ q (Pick.toReal a) ⊆ (embeddedAgreementEdges h)ᶜ := by
    intro r hr
    rw [segment_eq_image] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    by_cases ht0 : t = 0
    · subst t
      simpa using hqXi
    by_cases ht1 : t = 1
    · subst t
      simpa using notMem_embeddedAgreementEdges_of_l1Dist_lt haodd (by
        simp [l1Dist])
    have hopen : l1Dist ((1 - t) • q + t • Pick.toReal a) (Pick.toReal a) < 1 := by
      rw [l1Dist_segment_right _ _ ht]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht' : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hnonneg : 0 ≤ l1Dist q (Pick.toReal a) :=
        add_nonneg (abs_nonneg _) (abs_nonneg _)
      change l1Dist q (Pick.toReal a) ≤ 1 at hqD
      calc
        (1 - t) * l1Dist q (Pick.toReal a) ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left hqD (sub_nonneg.mpr ht.2)
        _ < 1 := by nlinarith
    exact notMem_embeddedAgreementEdges_of_l1Dist_lt haodd hopen
  have hsegC := (convex_segment _ _).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ q (Pick.toReal a)) hsub
  rw [← connectedComponentIn_eq hqC] at hsegC
  rw [← connectedComponentIn_eq hqSeed] at hsegC
  exact hsegC (right_mem_segment ℝ _ _)

/-- A closed diamond centred at the midpoint supplies finite local exclusion
for all diamonds other than its two interface sides. -/
lemma sideCenter_mem_complementComponent {h : Lattice → ℤ} {seed a : Lattice}
    (hs : OddFace seed) (haodd : OddFace a) {q : ℝ × ℝ}
    (hqC : q ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed))
    (hqD : q ∈ closedOddDiamond a) : a ∈ complementComponent h seed := by
  have hqXi : q ∉ embeddedAgreementEdges h := connectedComponentIn_subset _ _ hqC
  have hqSelf : q ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ q :=
    mem_connectedComponentIn hqXi
  have haC := oddCenter_mem_planarComponent_of_mem_diamond haodd hqSelf hqC hqXi hqD
  exact (mem_complementComponent_iff_toReal_mem_planarComponent hs haodd).mpr haC

/-- If a northeast interface segment lies in the closure of a rooted planar
component, at least one odd side face is in that discrete component. -/
theorem sideCenter_mem_of_segment_subset_closure_planarComponent
    {h : Lattice → ℤ} {r v : Lattice} (hs : OddFace r) (hv : OddFace v)
    (he : segment ℝ (Pick.toReal (v + (1, 0))) (Pick.toReal (v + (0, 1))) ⊆
      closure (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    v ∈ complementComponent h r ∨ v + (1, 1) ∈ complementComponent h r := by
  let p := interfaceMidpoint v
  have hmSeg : p ∈ segment ℝ (Pick.toReal (v + (1, 0)))
      (Pick.toReal (v + (0, 1))) :=
    mem_sharedSegment_northeast (interfaceMidpoint_mem_diamond v)
      (interfaceMidpoint_mem_northeastDiamond v)
  have hpcl : p ∈ closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) := he hmSeg
  by_cases hfirst : v ∈ complementComponent h r
  · exact Or.inl hfirst
  by_cases hsecond : v + (1, 1) ∈ complementComponent h r
  · exact Or.inr hsecond
  exfalso
  let W : Set Lattice := {a | |v.1 - a.1| + |v.2 - a.2| ≤ 4}
  have hW : W.Finite := (Set.finite_Icc (v - (4, 4)) (v + (4, 4))).subset (by
    intro a ha
    rw [Set.mem_Icc]
    change |v.1 - a.1| + |v.2 - a.2| ≤ 4 at ha
    change (v.1 - 4 ≤ a.1 ∧ v.2 - 4 ≤ a.2) ∧
      a.1 ≤ v.1 + 4 ∧ a.2 ≤ v.2 + 4
    rcases abs_cases (v.1 - a.1) with hx | hx <;>
      rcases abs_cases (v.2 - a.2) with hy | hy <;>
      simp only [hx, hy] at ha <;> omega)
  have hlocal : ∀ᶠ q in nhds p, ∀ a ∈ W, p ∉ closedOddDiamond a →
      q ∉ closedOddDiamond a :=
    hW.eventually_all.mpr fun a _ => by
      by_cases hpa : p ∈ closedOddDiamond a
      · exact Filter.Eventually.of_forall (fun q hn => (hn hpa).elim)
      · filter_upwards [(isClosed_closedOddDiamond a).compl_mem_nhds hpa] with q hq
        exact fun _ => hq
  have hball : ∀ᶠ q in nhds p, q ∈ Metric.ball p 1 := Metric.ball_mem_nhds p zero_lt_one
  have hno : ∀ᶠ q in nhds p, q ∉
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r) := by
    filter_upwards [hball, hlocal] with q hq hloc hqC
    obtain ⟨a, haodd, haD⟩ := exists_oddFace_mem_closedOddDiamond q
    have haC := sideCenter_mem_complementComponent hs haodd hqC haD
    have hpnot : p ∉ closedOddDiamond a := by
      intro hpD
      rcases oddDiamond_interfaceMidpoint_eq_or_eq hv haodd hpD with rfl | rfl
      · exact hfirst haC
      · exact hsecond haC
    have hvp : l1Dist p (Pick.toReal v) ≤ 1 := interfaceMidpoint_mem_diamond v
    have haq : l1Dist q (Pick.toReal a) ≤ 1 := haD
    have hpq : l1Dist p q ≤ 2 * dist p q := l1Dist_le_two_mul_dist p q
    have hqp : dist p q < 1 := by rw [dist_comm]; simpa [Metric.mem_ball] using hq
    have ht1 := l1Dist_triangle (Pick.toReal v) p q
    rw [l1Dist_comm (Pick.toReal v) p] at ht1
    have ht2 := l1Dist_triangle (Pick.toReal v) q (Pick.toReal a)
    have hcenter : l1Dist (Pick.toReal v) (Pick.toReal a) ≤ 4 := by linarith
    have haW : a ∈ W := by
      change |v.1 - a.1| + |v.2 - a.2| ≤ 4
      rw [l1Dist_toReal_eq_abs_add_abs] at hcenter
      exact_mod_cast hcenter
    exact hloc a haW hpnot haD
  have hfreq := mem_closure_iff_frequently.mp hpcl
  obtain ⟨q, hqC, hqno⟩ := hfreq.and_eventually hno |>.exists
  exact hqno hqC



/-- Unit lattice diagonals have distance one in the product sup metric. -/
lemma dist_toReal_unitDiagonal {a b : Lattice} (hd : DiagonalAdjacent a b) :
    dist (Pick.toReal a) (Pick.toReal b) = 1 := by
  rw [diagonalAdjacent_iff_coords] at hd
  rcases hd with hd | hd | hd | hd <;>
    simp [Prod.dist_eq, Pick.toReal, hd.1, hd.2]

/-- Northeast interface midpoint on its dual odd diagonal. -/
lemma interfaceMidpoint_mem_oddSegment (v : Lattice) :
    interfaceMidpoint v ∈ segment ℝ (Pick.toReal v) (Pick.toReal (v + (1, 1))) := by
  rw [segment_eq_image]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  apply Prod.ext <;> simp [interfaceMidpoint, Pick.toReal] <;> ring_nf

/-- The only unit even diagonal through the northeast midpoint is its own. -/
theorem evenDiagonal_eq_of_interfaceMidpoint {a b v : Lattice}
    (havodd : OddFace v) (haeven : EvenFace a) (hd : DiagonalAdjacent a b)
    (hp : interfaceMidpoint v ∈ segment ℝ (Pick.toReal a) (Pick.toReal b)) :
    (a = v + (1, 0) ∧ b = v + (0, 1)) ∨
      (a = v + (0, 1) ∧ b = v + (1, 0)) := by
  have hmid := even_odd_segment_intersection_eq_midpoint hd haeven (Or.inl rfl) havodd
    ⟨hp, interfaceMidpoint_mem_oddSegment v⟩
  have htarget : v + (1, 0) + (v + (0, 1)) = v + (v + (1, 1)) := by
    apply Prod.ext <;> dsimp <;> omega
  have hmid' : a + b = (v + (1, 0)) + (v + (0, 1)) := hmid.trans htarget.symm
  have hheven : EvenFace (v + (1, 0)) := evenFace_east_of_oddFace havodd
  exact eq_or_swap_of_diagonal_midpoint hd (Or.inr (Or.inr (Or.inr (by
    apply Prod.ext <;> dsimp <;> omega)))) haeven hheven hmid'

/-- A segment endpoint pair agrees with the northeast endpoints up to swap. -/
theorem agreement_eq_of_interfaceMidpoint {h : Lattice → ℤ} {a b v : Lattice}
    (havodd : OddFace v) (ha : AgreementDiagonal h a b)
    (hp : interfaceMidpoint v ∈ segment ℝ (Pick.toReal a) (Pick.toReal b)) :
    (a = v + (1, 0) ∧ b = v + (0, 1)) ∨
      (a = v + (0, 1) ∧ b = v + (1, 0)) :=
  evenDiagonal_eq_of_interfaceMidpoint havodd ha.2.1 ha.1 hp


/-- The closure of a planar region is contained in its filled region. -/
lemma closure_subset_filledPlanarRegion {C : Set (ℝ × ℝ)} :
    closure C ⊆ filledPlanarRegion C := by
  intro p hp
  change Bornology.IsBounded (connectedComponentIn (closure C)ᶜ p)
  rw [connectedComponentIn_eq_empty (by simpa only [mem_compl_iff, not_not] using hp)]
  exact Bornology.isBounded_empty

/-- The two side diamonds of an exact external edge cannot both consist of
filled points off the agreement graph.  This is the exterior-versus-hole
distinction at the edge midpoint. -/
theorem not_both_sideDiamonds_filled_of_mem_planarExternalBoundary_northeast
    {h : Lattice → ℤ} {r v : Lattice} (_hs : OddFace r) (hv : OddFace v)
    (he : (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))
    (hvFill : ∀ q, q ∉ embeddedAgreementEdges h → q ∈ closedOddDiamond v →
      q ∈ filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))
    (hwFill : ∀ q, q ∉ embeddedAgreementEdges h →
      q ∈ closedOddDiamond (v + (1, 1)) →
      q ∈ filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    False := by
  let C := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)
  let p := interfaceMidpoint v
  have hmSeg : p ∈ segment ℝ (Pick.toReal (v + (1, 0)))
      (Pick.toReal (v + (0, 1))) :=
    mem_sharedSegment_northeast (interfaceMidpoint_mem_diamond v)
      (interfaceMidpoint_mem_northeastDiamond v)
  have hpcl : p ∈ closure (filledPlanarRegion C)ᶜ := (he.2 hmSeg).2
  have hi : Isometry Pick.toReal := Real.isometry_intCast.prodMap Real.isometry_intCast
  have hcompact : IsCompact (Metric.closedBall p 4) := isCompact_closedBall _ _
  let K : Set Lattice := Pick.toReal ⁻¹' Metric.closedBall p 4
  have hK : K.Finite :=
    (hi.isClosedEmbedding.isCompact_preimage hcompact).finite_of_discrete
  have hKK : (K ×ˢ K).Finite := hK.prod hK
  have hsegments : ∀ᶠ q in nhds p, ∀ e ∈ K ×ˢ K,
      p ∉ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) →
      q ∉ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) :=
    hKK.eventually_all.mpr fun e _ => by
      have hc : IsClosed (segment ℝ (Pick.toReal e.1) (Pick.toReal e.2)) := by
        rw [segment_eq_image]
        exact (isCompact_Icc.image (by fun_prop)).isClosed
      by_cases hps : p ∈ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2)
      · exact Filter.Eventually.of_forall (fun q hn => (hn hps).elim)
      · filter_upwards [hc.compl_mem_nhds hps] with q hq
        exact fun _ => hq
  let W : Set Lattice := {a | |v.1 - a.1| + |v.2 - a.2| ≤ 4}
  have hW : W.Finite := (Set.finite_Icc (v - (4, 4)) (v + (4, 4))).subset (by
    intro a ha
    rw [Set.mem_Icc]
    change |v.1 - a.1| + |v.2 - a.2| ≤ 4 at ha
    change (v.1 - 4 ≤ a.1 ∧ v.2 - 4 ≤ a.2) ∧
      a.1 ≤ v.1 + 4 ∧ a.2 ≤ v.2 + 4
    rcases abs_cases (v.1 - a.1) with hx | hx <;>
      rcases abs_cases (v.2 - a.2) with hy | hy <;>
      simp only [hx, hy] at ha <;> omega)
  have hdiamonds : ∀ᶠ q in nhds p, ∀ a ∈ W, p ∉ closedOddDiamond a →
      q ∉ closedOddDiamond a :=
    hW.eventually_all.mpr fun a _ => by
      by_cases hpa : p ∈ closedOddDiamond a
      · exact Filter.Eventually.of_forall (fun q hn => (hn hpa).elim)
      · filter_upwards [(isClosed_closedOddDiamond a).compl_mem_nhds hpa] with q hq
        exact fun _ => hq
  have hball : ∀ᶠ q in nhds p, q ∈ Metric.ball p 1 := Metric.ball_mem_nhds p zero_lt_one
  have hno : ∀ᶠ q in nhds p, q ∉ (filledPlanarRegion C)ᶜ := by
    filter_upwards [hball, hsegments, hdiamonds] with q hq hsegLocal hdiaLocal hqU
    have hqXi : q ∉ embeddedAgreementEdges h := by
      intro hmem
      obtain ⟨a, b, ha, hseg⟩ := hmem
      have hqu : dist q (Pick.toReal a) ≤ 1 := by
        calc
          dist q (Pick.toReal a) = dist (Pick.toReal a) q := dist_comm _ _
          _ ≤ dist (Pick.toReal a) q + dist q (Pick.toReal b) :=
            le_add_of_nonneg_right dist_nonneg
          _ = 1 := (dist_add_dist_of_mem_segment hseg).trans
            (dist_toReal_unitDiagonal ha.1)
      have hzq : dist (Pick.toReal b) q ≤ 1 := by
        calc
          dist (Pick.toReal b) q = dist q (Pick.toReal b) := dist_comm _ _
          _ ≤ dist (Pick.toReal a) q + dist q (Pick.toReal b) :=
            le_add_of_nonneg_left dist_nonneg
          _ = 1 := (dist_add_dist_of_mem_segment hseg).trans
            (dist_toReal_unitDiagonal ha.1)
      have hqp : dist q p < 1 := by simpa [Metric.mem_ball, dist_comm] using hq
      have huq : dist (Pick.toReal a) q ≤ 1 := by simpa [dist_comm] using hqu
      have haK : a ∈ K := by
        change dist (Pick.toReal a) p ≤ 4
        have ht := dist_triangle (Pick.toReal a) q p
        linarith
      have hbK : b ∈ K := by
        change dist (Pick.toReal b) p ≤ 4
        have ht := dist_triangle (Pick.toReal b) q p
        linarith
      have hpsegment : p ∈ segment ℝ (Pick.toReal a) (Pick.toReal b) := by
        by_contra hn
        exact hsegLocal (a, b) ⟨haK, hbK⟩ hn hseg
      rcases agreement_eq_of_interfaceMidpoint hv ha hpsegment with ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · exact hqU (closure_subset_filledPlanarRegion ((he.2 hseg).1))
      · rw [segment_symm ℝ (Pick.toReal (v + (0, 1)))
          (Pick.toReal (v + (1, 0)))] at hseg
        exact hqU (closure_subset_filledPlanarRegion ((he.2 hseg).1))
    obtain ⟨a, haodd, haD⟩ := exists_oddFace_mem_closedOddDiamond q
    have hvp : l1Dist p (Pick.toReal v) ≤ 1 := interfaceMidpoint_mem_diamond v
    have hqp : dist p q < 1 := by rw [dist_comm]; simpa [Metric.mem_ball] using hq
    have haq : l1Dist q (Pick.toReal a) ≤ 1 := haD
    have hpq : l1Dist p q ≤ 2 * dist p q := l1Dist_le_two_mul_dist p q
    have ht1 := l1Dist_triangle (Pick.toReal v) p q
    rw [l1Dist_comm (Pick.toReal v) p] at ht1
    have ht2 := l1Dist_triangle (Pick.toReal v) q (Pick.toReal a)
    have hcenter : l1Dist (Pick.toReal v) (Pick.toReal a) ≤ 4 := by linarith
    have haW : a ∈ W := by
      change |v.1 - a.1| + |v.2 - a.2| ≤ 4
      rw [l1Dist_toReal_eq_abs_add_abs] at hcenter
      exact_mod_cast hcenter
    have hpD : p ∈ closedOddDiamond a := by
      by_contra hn
      exact hdiaLocal a haW hn haD
    rcases oddDiamond_interfaceMidpoint_eq_or_eq hv haodd hpD with rfl | rfl
    · exact hqU (hvFill q hqXi haD)
    · exact hqU (hwFill q hqXi haD)
  have hfreq := mem_closure_iff_frequently.mp hpcl
  obtain ⟨q, hqU, hqno⟩ := hfreq.and_eventually hno |>.exists
  exact hqno hqU

/-- Both northeast side cells cannot lie inside the component when their
segment is in the exact planar external boundary. -/
theorem not_both_sideCenters_mem_of_mem_planarExternalBoundary
    {h : Lattice → ℤ} {r v : Lattice} (hs : OddFace r) (hv : OddFace v)
    (he : (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))
    (hfirst : v ∈ complementComponent h r)
    (hsecond : v + (1, 1) ∈ complementComponent h r) : False := by
  let C := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)
  apply not_both_sideDiamonds_filled_of_mem_planarExternalBoundary_northeast hs hv he
  · exact fun _ hqXi haD => subset_filledPlanarRegion C
      (planarComponent_of_mem_closedOddDiamond hs hv hfirst hqXi haD)
  · exact fun _ hqXi haD => subset_filledPlanarRegion C
      (planarComponent_of_mem_closedOddDiamond hs (oddFace_of_diagonal
        (Or.inl rfl) hv) hsecond hqXi haD)

/-- The exact planar external boundary of an actual rooted component is made
of side-cell cuts, hence lies in its native dual-interface graph. -/
theorem oddCellCut_of_mem_planarExternalBoundary_northeast
    {h : Lattice → ℤ} {r v : Lattice} (hs : OddFace r) (hv : OddFace v)
    (he : (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    oddCellCut (complementComponent h r) v (v + (1, 1)) := by
  have hmSeg : interfaceMidpoint v ∈ segment ℝ (Pick.toReal (v + (1, 0)))
      (Pick.toReal (v + (0, 1))) :=
    mem_sharedSegment_northeast (interfaceMidpoint_mem_diamond v)
      (interfaceMidpoint_mem_northeastDiamond v)
  have hone := sideCenter_mem_of_segment_subset_closure_planarComponent hs hv
    (fun q hq => (he.2 hq).1)
  refine ⟨Or.inl rfl, ?_⟩
  rcases hone with hfirst | hsecond
  · have hn : v + (1, 1) ∉ complementComponent h r := by
      intro hboth
      exact not_both_sideCenters_mem_of_mem_planarExternalBoundary hs hv he hfirst hboth
    exact Or.inl ⟨hfirst, hn⟩
  · have hn : v ∉ complementComponent h r := by
      intro hboth
      exact not_both_sideCenters_mem_of_mem_planarExternalBoundary hs hv he hboth hsecond
    exact Or.inr ⟨hsecond, hn⟩


/-- Direct native consumer of the exact external side-cell cut: the northeast
external edge is an actual edge of the component's dual-interface graph. -/
theorem dualBoundaryAdj_of_mem_planarExternalBoundary_northeast
    {h : Lattice → ℤ} {r v : Lattice} (hs : OddFace r) (hv : OddFace v)
    (he : (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    dualBoundaryAdj (complementComponent h r) (v + (1, 0)) (v + (0, 1)) := by
  have hcut := oddCellCut_of_mem_planarExternalBoundary_northeast hs hv he
  have hone : OddFace (v + (1, 1)) := oddFace_of_diagonal (Or.inl rfl) hv
  have heven : EvenFace (v + (0, 1)) := evenFace_of_diagonal he.1.1 he.1.2.1
  refine ⟨he.1.1, he.1.2.1, heven, v, v + (1, 1), hv, hone, hcut, ?_⟩
  apply Prod.ext <;> dsimp <;> omega

/-- In particular the literal external northeast edge belongs to the actual
finite dual-interface graph. -/
theorem mem_dualBoundaryGraph_of_mem_planarExternalBoundary_northeast
    {h : Lattice → ℤ} {r v : Lattice} (hs : OddFace r) (hv : OddFace v)
    (he : (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    (dualBoundaryGraph (complementComponent h r)).Adj (v + (1, 0)) (v + (0, 1)) :=
  dualBoundaryAdj_of_mem_planarExternalBoundary_northeast hs hv he

end SquareIce.TorusLimit
