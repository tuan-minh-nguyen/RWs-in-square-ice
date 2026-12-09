import SquareIce.Probability.DKKLMAnnulusHitInterval
import SquareIce.Components.ContinuousArmHighThresholdTransfer

set_option autoImplicit false
set_option warningAsError true

/-!
# Local alternating arms in the annular grid

We keep the terminal endpoints of the last-exit subpaths on the original
outer boundary. The order on that boundary determines the order of the
last exits around the local square. Together with the consecutive-block
result, this proves the visit bound used in DKKLM, arXiv:2603.06268v1, (343).
-/

open Set
open scoped BigOperators Classical

namespace SquareIce.SeparatedAnnulusGrid

private theorem cyclicallyOrdered_of_strictMono_squareBoundaryArclength
    {ι : Type*} [Preorder ι] {x : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {s : ι → ℝ × ℝ}
    (hs : ∀ i, squareDistance x (s i) = r)
    (hmono : StrictMono (fun i => squareBoundaryArclength x r (s i))) :
    CyclicallyOrdered (fun i => (↑(squareBoundaryArclength x r (s i) / r) : AddCircle (8 : ℝ))) := by
  have hmem (i : ι) : squareBoundaryArclength x r (s i) / r ∈ Ico 0 8 := by
    obtain ⟨h₁, h₂⟩ := squareBoundaryArclength_mem_Ico hr (hs i)
    exact ⟨div_nonneg h₁ hr.le, (div_lt_iff₀ hr).2 h₂⟩
  refine ⟨_, fun _ => rfl, fun i j hij => (div_lt_div_iff_of_pos_right hr).2 (hmono hij), ?_⟩
  intro i j
  linarith [(hmem i).2, (hmem j).1]

private theorem cyclicallyOrdered_cyclicArmBlock {n k : ℕ} (hn : 0 < 2 * n)
    {p : Fin (2 * n) → AddCircle (8 : ℝ)} (hp : CyclicallyOrdered p)
    (hkn : k ≤ n) (a : ℕ) : CyclicallyOrdered (fun i => p (cyclicArmBlock hkn a i)) := by
  let b : Fin (2 * n) := ⟨a % (2 * n), Nat.mod_lt _ hn⟩
  let f (i : Fin (2 * k)) : Fin (2 * n) := ⟨i.val, i.isLt.trans_le (Nat.mul_le_mul_left 2 hkn)⟩
  have hf : StrictMono f := fun _ _ hij => hij
  have hi (i : Fin (2 * k)) : cyclicArmBlock hkn a i = f i + b := by
    apply Fin.ext
    change (i.val + a) % (2 * n) = (i.val + a % (2 * n)) % (2 * n)
    rw [Nat.add_mod_mod]
  simpa only [hi] using (hp.rotate (by norm_num) b).comp_strictMono hf

private theorem alternatingArms_of_even_closedSquare_visits
    {Splus Sminus : Set (ℝ × ℝ)} {n k : ℕ} {x y c : ℝ × ℝ} {r R a b : ℝ}
    (hr : 0 < r) (hxy : dist y x < R - r)
    (ha : 0 < a) (hab : a < b) (hyc : dist y c < R - a)
    {s e : Fin (2 * n) → ℝ × ℝ} (γ : ∀ i, Path (s i) (e i)) (first : Bool)
    (hs : ∀ i, squareDistance x (s i) = r)
    (he : ∀ i, squareDistance y (e i) = R)
    (hγ : ∀ i z, z ∈ range (γ i) → r ≤ dist z x ∧ dist z y ≤ R)
    (hd : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (horder : CyclicallyOrdered
      (fun i => (↑(squareBoundaryArclength x r (s i) / r) : AddCircle (8 : ℝ))))
    (hsign : ∀ i, range (γ i) ⊆
      if (i.val % 2 = 0) ↔ first = true then Splus else Sminus)
    (hkn : k ≤ n) (j : ℕ)
    (hvisit : ∀ i, (range (γ (cyclicArmBlock hkn j i)) ∩ Metric.closedBall c a).Nonempty)
    (hend : ∀ i, b < dist (e i) c) :
    HasContinuousAlternatingArms Splus Sminus c a b k := by
  by_cases hk : k = 0
  · subst k
    exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, first, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let f := cyclicArmBlock hkn j
  let p (i : Fin (2 * k)) := (γ (f i)).extend (lastSquareExit (γ (f i)) c a)
  have hpa (i : Fin (2 * k)) : squareDistance c (p i) = a := by
    rw [squareDistance_eq_dist]
    exact (lastSquareExit_spec (γ (f i)) (hvisit i) (hab.trans (hend (f i)))).2.1
  have htail (i : Fin (2 * k)) :=
    exists_tail_from_lastSquareExit (γ (f i)) (hvisit i) (hab.trans (hend (f i)))
  choose δ hδsub hδout using htail
  have hδ (i : Fin (2 * k)) (z : ℝ × ℝ) (hz : z ∈ range (δ i)) :
      a ≤ dist z c ∧ dist z y ≤ R := by
    refine ⟨?_, (hγ _ _ (hδsub i hz)).2⟩
    by_cases hp : z = p i
    · rw [hp, ← squareDistance_eq_dist, hpa]
    · exact le_of_lt (lt_of_not_ge (hδout i ⟨hz, hp⟩))
  have hδdis : Pairwise (fun i l => Disjoint (range (δ i)) (range (δ l))) :=
    fun i l hil => (hd (f.injective.ne hil)).mono (hδsub i) (hδsub l)
  have houter := (cyclicallyOrdered_iff_of_disjoint_nestedSquare_paths hr hxy γ hs he hγ hd).mp horder
  have hblock := cyclicallyOrdered_cyclicArmBlock (by omega) houter hkn j
  have hlocal := (cyclicallyOrdered_iff_of_disjoint_nestedSquare_paths ha hyc δ hpa
      (fun i => he (f i)) hδ hδdis).mpr hblock
  have hmem (i : Fin (2 * k)) : squareBoundaryArclength c a (p i) / a ∈ Ico 0 8 := by
    obtain ⟨h₁, h₂⟩ := squareBoundaryArclength_mem_Ico ha (hpa i)
    exact ⟨div_nonneg h₁ ha.le, (div_lt_iff₀ ha).2 h₂⟩
  obtain ⟨l, hl⟩ := hlocal.exists_strictMono_rotate (by norm_num) (by omega) hmem
  apply hasContinuousAlternatingArms_of_lastExitOrder hab hkn γ first hd hsign
    j l.val hvisit (fun i => hend (f i))
  intro i u hiu
  exact (div_lt_div_iff_of_pos_right ha).1 (hl hiu)

/-- If a local square lies in the global annulus, its visits can be charged
to alternating arms crossing the local annulus, with a loss of at most one. -/
theorem exists_alternatingArms_of_closedSquare_visits
    {Splus Sminus : Set (ℝ × ℝ)} {n : ℕ} {x y c : ℝ × ℝ} {r R a b : ℝ}
    (hr : 0 < r) (hxy : dist y x < R - r)
    (ha : 0 < a) (hab : a < b) (hyc : dist y c < R - a)
    {s e : Fin (2 * n) → ℝ × ℝ} (γ : ∀ i, Path (s i) (e i)) (first : Bool)
    (hs : ∀ i, squareDistance x (s i) = r)
    (he : ∀ i, squareDistance y (e i) = R)
    (hγ : ∀ i z, z ∈ range (γ i) → r ≤ dist z x ∧ dist z y ≤ R)
    (hd : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (hmono : StrictMono (fun i => squareBoundaryArclength x r (s i)))
    (hsign : ∀ i, range (γ i) ⊆
      if (i.val % 2 = 0) ↔ first = true then Splus else Sminus)
    (hA : ∀ z ∈ Metric.closedBall c a, r ≤ dist z x ∧ dist z y ≤ R)
    (hend : ∀ i, b < dist (e i) c) :
    ∃ k, (Finset.univ.filter
      fun i => (range (γ i) ∩ Metric.closedBall c a).Nonempty).card ≤ 2 * k + 1 ∧
      HasContinuousAlternatingArms Splus Sminus c a b k := by
  have horder := cyclicallyOrdered_of_strictMono_squareBoundaryArclength hr hs hmono
  obtain ⟨k, hkn, j, hcard, hvisit⟩ := exists_even_block_of_convex_visits hr hxy γ hs he hγ hd
    horder (convex_closedBall c a) hA
  refine ⟨k, hcard, ?_⟩
  exact alternatingArms_of_even_closedSquare_visits hr hxy ha hab hyc γ first hs he hγ hd
    horder hsign hkn j hvisit hend

/-- The sum of the doubled local pair counts is at least the grid threshold in
(343) when the global annulus has the specified number of alternating
arms. The inner square of each local annulus has radius `a + 1`. -/
theorem threshold_le_sum_grid_continuousAgreementArmPairCount
    (height : ℤ × ℤ → ℤ) (x : ℝ × ℝ) {a : ℝ} (ha : 4 ≤ a)
    {m K : ℕ} (hm : 4 ≤ m) (hK : 1 ≤ K)
    (hshift : a + 1 ≤ 2 * a - 1)
    (harm : continuousAgreementArmEvent height x
      (4 * (m : ℝ) * a + 1) (8 * (m : ℝ) * a - 1) (50 * K * m)) :
    25 * K * m ^ 2 ≤ 2 * (∑ u : annulusGrid m,
      continuousAgreementArmPairCount height (gridCentre x a u.val)
        (a + 1) (2 * a - 1) hshift) := by
  obtain ⟨s, e, γ, first, horder, hdisj, hpath⟩ := harm
  let r := 4 * (m : ℝ) * a + 1
  let R := 8 * (m : ℝ) * a - 1
  have hs (i : Fin (2 * (50 * K * m))) : squareDistance x (s i) = r := (hpath i).1
  have he (i : Fin (2 * (50 * K * m))) : squareDistance x (e i) = R := (hpath i).2.1
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) ≤ (m : ℝ) * a := mul_nonneg (Nat.cast_nonneg m) (by linarith)
  have hw : 2 ≤ (2 * (m : ℝ) - 3) * a := by
    have hmul := mul_nonneg (show 0 ≤ 2 * (m : ℝ) - 3 by linarith)
      (show 0 ≤ a - 4 by linarith)
    linarith
  have hr : 0 < r := by dsimp only [r]; linarith
  have hR : r < R := by dsimp only [r, R]; linarith
  have hγ (i : Fin (2 * (50 * K * m))) (z : ℝ × ℝ) (hz : z ∈ range (γ i)) :
      r ≤ dist z x ∧ dist z x ≤ R := by
    rw [← squareDistance_eq_dist]
    by_cases hz' : z = s i
    · rw [hz', hs]
      exact ⟨le_rfl, hR.le⟩
    · have hh := (hpath i).2.2.1 ⟨hz, hz'⟩
      exact ⟨hh.1.le, hh.2⟩
  have hvis (i : Fin (2 * (50 * K * m))) :=
    exists_clipped_grid_visits (by linarith : 2 ≤ a) (by omega : 2 ≤ m) (γ i) (hs i) (he i)
  choose selected hselected using hvis
  let count (u : annulusGrid m) :=
    continuousAgreementArmPairCount height (gridCentre x a u.val) (a + 1) (2 * a - 1) hshift
  have hcount (u : annulusGrid m) : selectedTileVisitCount selected u ≤ 2 * count u + 1 := by
    let c := gridCentre x a u.val
    by_cases hu : ∃ i, u ∈ range (selected i)
    · obtain ⟨i, j, hj⟩ := hu
      have hAann : ∀ z ∈ Metric.closedBall c (a + 1), r ≤ dist z x ∧ dist z x ≤ R := by
        intro z hz
        have hz' := (hselected i j).2.1 (by simpa only [hj] using hz)
        change squareDistance x z ∈ Ioo r R at hz'
        rw [squareDistance_eq_dist] at hz'
        exact ⟨hz'.1.le, hz'.2.le⟩
      have hc : dist c x ≤ (6 * (m : ℝ) + 1) * a := by
        rw [← squareDistance_eq_dist]
        apply enlargedGridBox_subset_square (by linarith) u.property
        change |c.1 - c.1| ≤ 2 * a ∧ |c.2 - c.2| ≤ 2 * a
        simpa only [sub_self, abs_zero] using And.intro (by linarith : 0 ≤ 2 * a)
          (by linarith : 0 ≤ 2 * a)
      have hx : dist x c < R - (a + 1) := by
        rw [dist_comm x c]
        dsimp only [R]
        linarith
      have hlast (l : Fin (2 * (50 * K * m))) : 2 * a - 1 < dist (e l) c := by
        have hdel := dist_triangle (e l) c x
        rw [← squareDistance_eq_dist, he] at hdel
        dsimp only [R] at hdel
        linarith
      obtain ⟨k, hk, hlocal⟩ := exists_alternatingArms_of_closedSquare_visits hr
        (by simpa only [dist_self] using sub_pos.mpr hR) (by linarith : 0 < a + 1)
        (by linarith : a + 1 < 2 * a - 1) hx γ first hs he hγ hdisj horder
        (fun i => (hpath i).2.2.2) hAann hlast
      have hk' : k ≤ count u :=
        (continuousAgreementArmEvent_iff_le height c hshift k).mp hlocal
      have hcard : selectedTileVisitCount selected u ≤
          (Finset.univ.filter fun i => (range (γ i) ∩ Metric.closedBall c (a + 1)).Nonempty).card := by
        unfold selectedTileVisitCount
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨j, hj⟩ := hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hj] using (hselected i j).1⟩
      omega
    · have hzero : selectedTileVisitCount selected u = 0 := by
        unfold selectedTileVisitCount
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hu ⟨i, hi⟩
      rw [hzero]
      exact Nat.zero_le _
  have hsize := mul_le_two_mul_sum_add_card_of_gridVisits selected count hcount
  rw [Fintype.card_coe, card_annulusGrid] at hsize
  have hlen : m ≤ 2 * (m - 2) := by omega
  have htotal := Nat.mul_le_mul_left (50 * K * m) hlen
  have h₁ : 50 * K * m * m = 50 * K * m ^ 2 := by ring
  have h₂ : 50 * K * m * (2 * (m - 2)) = 2 * (50 * K * m) * (m - 2) := by ring
  rw [h₁, h₂] at htotal
  have h₃ : 50 * K * m ^ 2 = 25 * K * m ^ 2 + 25 * K * m ^ 2 := by ring
  rw [h₃] at htotal
  have hcost : 20 * m ^ 2 ≤ 25 * K * m ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  change 25 * K * m ^ 2 ≤ 2 * (∑ u, count u)
  omega

/-- The deterministic inclusion in DKKLM (343) for the actual signed
counter. Each local counter is at least twice its pair count. -/
theorem sum_grid_continuousSignedK_ge_of_continuousSignedK
    (height : ℤ × ℤ → ℤ) (x : ℝ × ℝ) {a : ℝ} (ha : 4 ≤ a)
    {m K : ℕ} (hm : 4 ≤ m) (hK : 1 ≤ K)
    (hshift : a + 1 ≤ 2 * a - 1)
    (hshift' : 4 * (m : ℝ) * a + 1 ≤ 8 * (m : ℝ) * a - 1)
    {s t : ℤ}
    (hglobal : 100 * K * m ≤ continuousSignedK height x
       (4 * (m : ℝ) * a) (8 * (m : ℝ) * a) hshift' s t) :
    25 * K * m ^ 2 ≤ ∑ u : annulusGrid m,
      continuousSignedK height (gridCentre x a u.val) a (2 * a) hshift s t := by
  have hKm : 2 ≤ 100 * K * m :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < m)).trans'
      ((Nat.le_mul_of_pos_right 100 (by omega : 0 < K)).trans' (by norm_num))
  have hpair := (two_le_threshold_continuousSignedK_iff height x hshift' s t hKm).mp hglobal
  have heq : 100 * K * m = 2 * (50 * K * m) := by ring
  rw [heq] at hpair
  have harm := (continuousAgreementArmEvent_iff_le height x hshift' _).mpr
    (Nat.le_of_mul_le_mul_left hpair (by norm_num))
  have hbound := threshold_le_sum_grid_continuousAgreementArmPairCount height x ha hm hK hshift harm
  rw [Finset.mul_sum] at hbound
  apply hbound.trans
  apply Finset.sum_le_sum
  intro u _
  unfold continuousSignedK
  exact le_max_right _ _

end SquareIce.SeparatedAnnulusGrid

namespace SquareIce

open SeparatedAnnulusGrid

/-- Restricting to a concentric subannulus preserves the number of alternating
arms if its outer boundary lies strictly inside the original outer boundary. -/
theorem HasContinuousAlternatingArms.of_concentric_subannulus
    {Splus Sminus : Set (ℝ × ℝ)} {x : ℝ × ℝ} {r R a b : ℝ} {k : ℕ}
    (harm : HasContinuousAlternatingArms Splus Sminus x r R k)
    (hr : 0 < r) (hra : r ≤ a) (hab : a < b) (hbR : b < R) :
    HasContinuousAlternatingArms Splus Sminus x a b k := by
  obtain ⟨s, e, γ, first, hm, hd, hdata⟩ := harm
  have hs (i : Fin (2 * k)) : squareDistance x (s i) = r := (hdata i).1
  have he (i : Fin (2 * k)) : squareDistance x (e i) = R := (hdata i).2.1
  have hγ (i : Fin (2 * k)) (z : ℝ × ℝ) (hz : z ∈ range (γ i)) :
      r ≤ dist z x ∧ dist z x ≤ R := by
    rw [← squareDistance_eq_dist]
    by_cases hz' : z = s i
    · rw [hz', hs]
      exact ⟨le_rfl, hra.trans (hab.trans hbR).le⟩
    · obtain ⟨h₁, h₂⟩ := (hdata i).2.2.1 ⟨hz, hz'⟩
      exact ⟨h₁.le, h₂⟩
  have horder := cyclicallyOrdered_of_strictMono_squareBoundaryArclength hr hs hm
  have hin : dist x x < R - r := by simpa only [dist_self] using sub_pos.mpr (hra.trans_lt (hab.trans hbR))
  have hloc : dist x x < R - a := by simpa only [dist_self] using sub_pos.mpr (hab.trans hbR)
  have hvis (i : Fin (2 * k)) : (range (γ i) ∩ Metric.closedBall x a).Nonempty := by
    refine ⟨s i, ⟨⟨0, (γ i).source⟩, ?_⟩⟩
    simpa only [Metric.mem_closedBall, ← squareDistance_eq_dist, hs] using hra
  have hend (i : Fin (2 * k)) : b < dist (e i) x := by
    simpa only [← squareDistance_eq_dist, he] using hbR
  exact alternatingArms_of_even_closedSquare_visits hr hin (hr.trans_le hra) hab hloc
    γ first hs he hγ hd horder (fun i => (hdata i).2.2.2) le_rfl 0 (fun _ => hvis _) hend

/-- The global counter is at most the counter on a concentric subannulus
with a strictly smaller outer radius. We preserve the circuit defect
and restrict the alternating paths between the shifted boundaries. -/
theorem continuousSignedK_le_of_concentric_subannulus
    (height : ℤ × ℤ → ℤ) (x : ℝ × ℝ) {r R a b : ℝ}
    (hr : 0 ≤ r) (hshift : r + 1 ≤ R - 1)
    (hra : r ≤ a) (hbR : b < R) (hab : a + 1 < b - 1) (s t : ℤ) :
    continuousSignedK height x r R hshift s t ≤
      continuousSignedK height x a b hab.le s t := by
  have hc : continuousNestedCircuit height x a b s t →
      continuousNestedCircuit height x r R s t := by
    rintro ⟨γ, δ, hγ, hδ, ho, hi, hog, hig, hd, hx, hn⟩
    have hsub : realSquareAnnulus x a b ⊆ realSquareAnnulus x r R :=
      fun _ hz => ⟨hra.trans_lt hz.1, hz.2.trans hbR.le⟩
    exact ⟨γ, δ, hγ, hδ, ho, hi, hog.trans hsub, hig.trans hsub, hd, hx, hn⟩
  let k := continuousAgreementArmPairCount height x (r + 1) (R - 1) hshift
  have harm := (continuousAgreementArmEvent_iff_le height x hshift k).mpr le_rfl
  have hlocal := HasContinuousAlternatingArms.of_concentric_subannulus harm
    (by linarith : 0 < r + 1) (by linarith : r + 1 ≤ a + 1) hab (by linarith : b - 1 < R - 1)
  have hk : k ≤ continuousAgreementArmPairCount height x (a + 1) (b - 1) hab.le :=
    (continuousAgreementArmEvent_iff_le height x hab.le k).mp hlocal
  unfold continuousSignedK
  apply max_le_max _ (Nat.mul_le_mul_left 2 hk)
  by_cases hs : continuousNestedCircuit height x a b s t
  · rw [if_pos hs, if_pos (hc hs)]
  · rw [if_neg hs]
    split_ifs <;> omega

end SquareIce
