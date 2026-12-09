import SquareIce.TorusLimit.AgreementDiagonalGeometry

/-! # Finite checkerboard changes of the agreement-edge complement -/

namespace SquareIce.TorusLimit

noncomputable section

/-- Coordinates on the even diagonal lattice. -/
def evenDiagonalFace (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, p.1 - p.2)

/-- The odd face at the centre of the unit cell with lower-left corner `v`
in the even diagonal lattice. -/
def oddDiagonalFace (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + v.2 + 1, v.1 - v.2)

/-- `p` is one of the four corners of the even cell centred at the odd face `v`. -/
def IsCellCorner (p v : ℤ × ℤ) : Prop :=
  v.1 ≤ p.1 ∧ p.1 ≤ v.1 + 1 ∧ v.2 ≤ p.2 ∧ p.2 ≤ v.2 + 1

theorem evenFace_evenDiagonalFace (p : ℤ × ℤ) : EvenFace (evenDiagonalFace p) :=
  ⟨p.1, by simp only [evenDiagonalFace]; omega⟩

theorem oddFace_oddDiagonalFace (v : ℤ × ℤ) : OddFace (oddDiagonalFace v) :=
  ⟨v.1, by simp only [oddDiagonalFace]; omega⟩

theorem exists_evenDiagonalFace {p : ℤ × ℤ} (hp : EvenFace p) :
    ∃ u, evenDiagonalFace u = p := by
  obtain ⟨k, hk⟩ := hp
  refine ⟨(k, p.1 - k), Prod.ext ?_ ?_⟩ <;> simp only [evenDiagonalFace] <;> omega

theorem exists_oddDiagonalFace {v : ℤ × ℤ} (hv : OddFace v) :
    ∃ u, oddDiagonalFace u = v := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨(k, v.1 - k - 1), Prod.ext ?_ ?_⟩ <;> simp only [oddDiagonalFace] <;> omega

theorem evenDiagonalFace_injective : Function.Injective evenDiagonalFace := by
  intro p q h
  simp only [evenDiagonalFace, Prod.mk.injEq] at h
  apply Prod.ext <;> omega

theorem oddDiagonalFace_injective : Function.Injective oddDiagonalFace := by
  intro v w h
  simp only [oddDiagonalFace, Prod.mk.injEq] at h
  apply Prod.ext <;> omega

private theorem adjacent_evenDiagonalFace_oddDiagonalFace_iff {p v : ℤ × ℤ} :
    Adjacent (evenDiagonalFace p) (oddDiagonalFace v) ↔ IsCellCorner p v := by
  simp only [adjacent_iff_coords, evenDiagonalFace, oddDiagonalFace, IsCellCorner]
  omega

private theorem diagonalAdjacent_oddDiagonalFace_iff {v w : ℤ × ℤ} :
    DiagonalAdjacent (oddDiagonalFace v) (oddDiagonalFace w) ↔ Adjacent v w := by
  simp only [diagonalAdjacent_iff_coords, adjacent_iff_coords, oddDiagonalFace]
  omega

/-- Two nearest-neighbour odd cells are joined when their shared even edge
has unequal endpoint spins. -/
def DualOpenStep {α : Type*} (σ : (ℤ × ℤ) → α) (v w : ℤ × ℤ) : Prop :=
  Adjacent v w ∧ ∃ p q, IsCellCorner p v ∧ IsCellCorner p w ∧
    IsCellCorner q v ∧ IsCellCorner q w ∧ σ p ≠ σ q

theorem dualOpenStep_symm {α : Type*} {σ : (ℤ × ℤ) → α} {v w : ℤ × ℤ}
    (h : DualOpenStep σ v w) : DualOpenStep σ w v := by
  obtain ⟨hv, p, q, hpv, hpw, hqv, hqw, hpq⟩ := h
  exact ⟨adjacent_symm hv, p, q, hpw, hpv, hqw, hqv, hpq⟩

private theorem isCellCorner_translate_iff {p v t : ℤ × ℤ} :
    IsCellCorner (t + p) (t + v) ↔ IsCellCorner p v := by
  simp only [IsCellCorner, Prod.fst_add, Prod.snd_add]
  omega

theorem dualOpenStep_translate_iff {α : Type*} {σ : (ℤ × ℤ) → α} {v w t : ℤ × ℤ} :
    DualOpenStep (fun p => σ (t + p)) v w ↔ DualOpenStep σ (t + v) (t + w) := by
  have hadj : Adjacent v w ↔ Adjacent (t + v) (t + w) := by
    simp only [adjacent_iff_coords, Prod.fst_add, Prod.snd_add]
    omega
  constructor
  · rintro ⟨hv, p, q, hpv, hpw, hqv, hqw, hpq⟩
    exact ⟨hadj.mp hv, t + p, t + q, isCellCorner_translate_iff.mpr hpv,
      isCellCorner_translate_iff.mpr hpw, isCellCorner_translate_iff.mpr hqv,
      isCellCorner_translate_iff.mpr hqw, hpq⟩
  · rintro ⟨hv, p, q, hpv, hpw, hqv, hqw, hpq⟩
    have hp : t + (p - t) = p := by abel
    have hq : t + (q - t) = q := by abel
    refine ⟨hadj.mpr hv, p - t, q - t, (isCellCorner_translate_iff (t := t)).mp ?_,
      (isCellCorner_translate_iff (t := t)).mp ?_, (isCellCorner_translate_iff (t := t)).mp ?_,
      (isCellCorner_translate_iff (t := t)).mp ?_, ?_⟩
    · rwa [hp]
    · rwa [hp]
    · rwa [hq]
    · rwa [hq]
    · change σ (t + (p - t)) ≠ σ (t + (q - t))
      rwa [hp, hq]

theorem dualOpenStep_iff_oddOpenStep {h : (ℤ × ℤ) → ℤ} {v w : ℤ × ℤ} :
    DualOpenStep (fun p => evenSpin h (evenDiagonalFace p)) v w ↔
      OddOpenStep h (oddDiagonalFace v) (oddDiagonalFace w) := by
  constructor
  · rintro ⟨hv, p, q, hpv, hpw, hqv, hqw, hpq⟩
    exact ⟨diagonalAdjacent_oddDiagonalFace_iff.mpr hv, oddFace_oddDiagonalFace v,
      evenDiagonalFace p, evenDiagonalFace q, evenFace_evenDiagonalFace p,
      evenFace_evenDiagonalFace q, adjacent_evenDiagonalFace_oddDiagonalFace_iff.mpr hpv,
      adjacent_evenDiagonalFace_oddDiagonalFace_iff.mpr hpw,
      adjacent_evenDiagonalFace_oddDiagonalFace_iff.mpr hqv,
      adjacent_evenDiagonalFace_oddDiagonalFace_iff.mpr hqw, hpq⟩
  · rintro ⟨hv, _, p, q, hp, hq, hpv, hpw, hqv, hqw, hpq⟩
    obtain ⟨p', rfl⟩ := exists_evenDiagonalFace hp
    obtain ⟨q', rfl⟩ := exists_evenDiagonalFace hq
    exact ⟨diagonalAdjacent_oddDiagonalFace_iff.mp hv, p', q',
      adjacent_evenDiagonalFace_oddDiagonalFace_iff.mp hpv,
      adjacent_evenDiagonalFace_oddDiagonalFace_iff.mp hpw,
      adjacent_evenDiagonalFace_oddDiagonalFace_iff.mp hqv,
      adjacent_evenDiagonalFace_oddDiagonalFace_iff.mp hqw, hpq⟩

theorem dualOpenStep_iff_oddOpenStep_positive {h : (ℤ × ℤ) → ℤ} {v w : ℤ × ℤ} :
    DualOpenStep (fun p => decide (evenSpin h (evenDiagonalFace p) = 1)) v w ↔
      OddOpenStep h (oddDiagonalFace v) (oddDiagonalFace w) := by
  have hsign (p q : ℤ × ℤ) :
      (decide (evenSpin h (evenDiagonalFace p) = 1) ≠
        decide (evenSpin h (evenDiagonalFace q) = 1)) ↔
      evenSpin h (evenDiagonalFace p) ≠ evenSpin h (evenDiagonalFace q) := by
    rcases evenSpin_eq_or h (evenDiagonalFace p) with hp | hp <;>
      rcases evenSpin_eq_or h (evenDiagonalFace q) with hq | hq <;> simp [hp, hq]
  rw [← dualOpenStep_iff_oddOpenStep]
  constructor <;> rintro ⟨hadj, p, q, hpv, hpw, hqv, hqw, hpq⟩
  · exact ⟨hadj, p, q, hpv, hpw, hqv, hqw, (hsign p q).mp hpq⟩
  · exact ⟨hadj, p, q, hpv, hpw, hqv, hqw, (hsign p q).mpr hpq⟩

private def oddDiagonalIndex (v : ℤ × ℤ) : ℤ × ℤ :=
  ((v.1 + v.2 - 1) / 2, (v.1 - v.2 - 1) / 2)

private theorem oddDiagonalFace_oddDiagonalIndex {v : ℤ × ℤ} (hv : OddFace v) :
    oddDiagonalFace (oddDiagonalIndex v) = v := by
  obtain ⟨k, hk⟩ := hv
  apply Prod.ext <;> simp only [oddDiagonalFace, oddDiagonalIndex] <;> omega

private theorem oddDiagonalIndex_oddDiagonalFace (v : ℤ × ℤ) :
    oddDiagonalIndex (oddDiagonalFace v) = v :=
  oddDiagonalFace_injective (oddDiagonalFace_oddDiagonalIndex (oddFace_oddDiagonalFace v))

/-- The diagonal-coordinate change preserves the components of the open
odd-face graph. -/
theorem dualOpenStep_eqvGen_iff {h : (ℤ × ℤ) → ℤ} {v w : ℤ × ℤ} :
    Relation.EqvGen (DualOpenStep (fun p => decide (evenSpin h (evenDiagonalFace p) = 1))) v w ↔
      oddDiagonalFace w ∈ complementComponent h (oddDiagonalFace v) := by
  let R := DualOpenStep (fun p => decide (evenSpin h (evenDiagonalFace p) = 1))
  change Relation.EqvGen R v w ↔ Relation.EqvGen (OddOpenStep h) (oddDiagonalFace v) (oddDiagonalFace w)
  constructor
  · intro hpath
    induction hpath with
    | rel a b hab => exact .rel _ _ (dualOpenStep_iff_oddOpenStep_positive.mp hab)
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ihab ihbc => exact .trans _ _ _ ihab ihbc
  · have pull {a b : ℤ × ℤ} (hpath : Relation.EqvGen (OddOpenStep h) a b) :
        Relation.EqvGen R (oddDiagonalIndex a) (oddDiagonalIndex b) := by
      induction hpath with
      | rel a b hab =>
        apply Relation.EqvGen.rel _ _
        apply dualOpenStep_iff_oddOpenStep_positive.mpr
        rw [oddDiagonalFace_oddDiagonalIndex hab.2.1,
          oddDiagonalFace_oddDiagonalIndex (oddFace_of_openStep hab)]
        exact hab
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ihab ihbc => exact .trans _ _ _ ihab ihbc
    intro hvw
    simpa only [oddDiagonalIndex_oddDiagonalFace] using pull hvw

/-- Even vertices whose spins may be changed. -/
def checkerboardSquare (n : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc 0 n ×ˢ Finset.Icc 0 n

theorem mem_checkerboardSquare {n : ℤ} {p : ℤ × ℤ} :
    p ∈ checkerboardSquare n ↔ (0 ≤ p.1 ∧ p.1 ≤ n) ∧ (0 ≤ p.2 ∧ p.2 ≤ n) := by
  simp only [checkerboardSquare, Finset.mem_product, Finset.mem_Icc]

/-- Odd cells that share an edge with the even square, including its interior
cells. The four exterior cells that meet the square in only a corner are
omitted. -/
def checkerboardDualRegion (n : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-1) n ×ˢ Finset.Ico 0 n) ∪ (Finset.Ico 0 n ×ˢ Finset.Icc (-1) n)

theorem mem_checkerboardDualRegion {n : ℤ} {v : ℤ × ℤ} :
    v ∈ checkerboardDualRegion n ↔
      ((-1 ≤ v.1 ∧ v.1 ≤ n) ∧ (0 ≤ v.2 ∧ v.2 < n)) ∨
      ((0 ≤ v.1 ∧ v.1 < n) ∧ (-1 ≤ v.2 ∧ v.2 ≤ n)) := by
  simp only [checkerboardDualRegion, Finset.mem_union, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Ico]

/-- Set the even spins in the square to one phase of the alternating field. -/
def checkerboardOverwrite (n : ℤ) (phase : Bool) (σ : (ℤ × ℤ) → Bool)
    (p : ℤ × ℤ) : Bool :=
  if p ∈ checkerboardSquare n then decide (Even (p.1 + p.2)) == phase else σ p

theorem checkerboardOverwrite_eq_of_not_mem {n : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} {p : ℤ × ℤ} (hp : p ∉ checkerboardSquare n) :
    checkerboardOverwrite n phase σ p = σ p := if_neg hp

private theorem mem_dualRegion_or_of_shared_corner {n : ℤ} {v w p : ℤ × ℤ}
    (hn : 0 < n) (hv : Adjacent v w) (hpv : IsCellCorner p v) (hpw : IsCellCorner p w)
    (hp : p ∈ checkerboardSquare n) : v ∈ checkerboardDualRegion n ∨ w ∈ checkerboardDualRegion n := by
  simp only [IsCellCorner] at hpv hpw
  rw [mem_checkerboardSquare] at hp
  rw [adjacent_iff_coords] at hv
  simp only [mem_checkerboardDualRegion]
  rcases hv with h | h | h | h <;> omega

/-- Neither of the common even endpoints of a dual edge outside the chosen
region is overwritten. -/
theorem dualOpenStep_checkerboardOverwrite_iff_of_not_mem {n : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} {v w : ℤ × ℤ} (hn : 0 < n)
    (hv : v ∉ checkerboardDualRegion n) (hw : w ∉ checkerboardDualRegion n) :
    DualOpenStep (checkerboardOverwrite n phase σ) v w ↔ DualOpenStep σ v w := by
  have hfixed (h : Adjacent v w) {p : ℤ × ℤ} (hpv : IsCellCorner p v)
      (hpw : IsCellCorner p w) : checkerboardOverwrite n phase σ p = σ p :=
    checkerboardOverwrite_eq_of_not_mem (fun hp =>
      (mem_dualRegion_or_of_shared_corner hn h hpv hpw hp).elim hv hw)
  constructor <;> rintro ⟨h, p, q, hpv, hpw, hqv, hqw, hpq⟩
  · exact ⟨h, p, q, hpv, hpw, hqv, hqw, by rwa [hfixed h hpv hpw, hfixed h hqv hqw] at hpq⟩
  · exact ⟨h, p, q, hpv, hpw, hqv, hqw, by rwa [hfixed h hpv hpw, hfixed h hqv hqw]⟩

private theorem checkerboardOverwrite_ne_of_adjacent {n : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} {p q : ℤ × ℤ} (hp : p ∈ checkerboardSquare n)
    (hq : q ∈ checkerboardSquare n) (hpq : Adjacent p q) :
    checkerboardOverwrite n phase σ p ≠ checkerboardOverwrite n phase σ q := by
  have hpar : Even (p.1 + p.2) ↔ ¬ Even (q.1 + q.2) := by
    rw [adjacent_iff_coords] at hpq
    simp only [Int.even_iff]
    rcases hpq with h | h | h | h <;> omega
  unfold checkerboardOverwrite
  rw [if_pos hp, if_pos hq]
  by_cases h : Even (p.1 + p.2)
  · have h' := hpar.mp h
    cases phase <;> simp [h, h']
  · have h' : Even (q.1 + q.2) := by simpa using mt hpar.mpr h
    cases phase <;> simp [h, h']

/-- The four odd cells touching the even square at one corner only. -/
def checkerboardDualCorners (n : ℤ) : Finset (ℤ × ℤ) :=
  ({-1, n} : Finset ℤ) ×ˢ ({-1, n} : Finset ℤ)

theorem mem_dualCorners_of_shared_corner {n : ℤ} {v p : ℤ × ℤ}
    (hpv : IsCellCorner p v) (hp : p ∈ checkerboardSquare n)
    (hv : v ∉ checkerboardDualRegion n) : v ∈ checkerboardDualCorners n := by
  simp only [IsCellCorner] at hpv
  rw [mem_checkerboardSquare] at hp
  simp only [mem_checkerboardDualRegion] at hv
  simp only [checkerboardDualCorners, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The originally open edges that leave the region stay open if the four
omitted odd corners were isolated. -/
theorem dualOpenStep_checkerboardOverwrite_of_outside {n : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} {v w : ℤ × ℤ} (hw : w ∉ checkerboardDualRegion n)
    (hcorners : ∀ c ∈ checkerboardDualCorners n, ∀ a, ¬ DualOpenStep σ a c)
    (h : DualOpenStep σ v w) : DualOpenStep (checkerboardOverwrite n phase σ) v w := by
  have hfixed {p : ℤ × ℤ} (hpw : IsCellCorner p w) :
      checkerboardOverwrite n phase σ p = σ p :=
    checkerboardOverwrite_eq_of_not_mem (fun hp =>
      hcorners w (mem_dualCorners_of_shared_corner hpw hp hw) v h)
  obtain ⟨hadj, p, q, hpv, hpw, hqv, hqw, hpq⟩ := h
  exact ⟨hadj, p, q, hpv, hpw, hqv, hqw, by rwa [hfixed hpw, hfixed hqw]⟩

/-- Requiring the same spin on all four even vertices of each omitted dual
cell makes those dual vertices isolated. -/
theorem not_dualOpenStep_of_checkerboardDualCorners {n : ℤ} {σ : (ℤ × ℤ) → Bool}
    {spin : Bool} (hσ : ∀ c ∈ checkerboardDualCorners n, ∀ p, IsCellCorner p c → σ p = spin)
    {c a : ℤ × ℤ} (hc : c ∈ checkerboardDualCorners n) : ¬ DualOpenStep σ a c := by
  rintro ⟨_, p, q, _, hpc, _, hqc, hpq⟩
  exact hpq ((hσ c hc p hpc).trans (hσ c hc q hqc).symm)

private def checkerboardCornerCoordinates (r : ℤ) : Finset ℤ :=
  {-r - 1, -r, r, r + 1}

private theorem mem_checkerboardCornerCoordinates {r z : ℤ} :
    z ∈ checkerboardCornerCoordinates r ↔ z = -r - 1 ∨ z = -r ∨ z = r ∨ z = r + 1 := by
  simp only [checkerboardCornerCoordinates, Finset.mem_insert, Finset.mem_singleton]

/-- Even faces at the corners of the four omitted odd cells for the square
whose even diagonal coordinates run from `-r` to `r`. -/
def checkerboardCenteredCornerSupport (r : ℤ) : Finset (ℤ × ℤ) :=
  (checkerboardCornerCoordinates r ×ˢ checkerboardCornerCoordinates r).image evenDiagonalFace

theorem evenFace_of_mem_checkerboardCenteredCornerSupport {r : ℤ} {p : ℤ × ℤ}
    (hp : p ∈ checkerboardCenteredCornerSupport r) : EvenFace p := by
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact evenFace_evenDiagonalFace q

theorem card_checkerboardCenteredCornerSupport_le (r : ℤ) :
    (checkerboardCenteredCornerSupport r).card ≤ 16 := by
  have hcard : (checkerboardCornerCoordinates r).card ≤ 4 := by
    have ha := Finset.card_insert_le (-r - 1) ({-r, r, r + 1} : Finset ℤ)
    have hb := Finset.card_insert_le (-r) ({r, r + 1} : Finset ℤ)
    have hc := Finset.card_insert_le r ({r + 1} : Finset ℤ)
    rw [Finset.card_singleton] at hc
    unfold checkerboardCornerCoordinates
    omega
  unfold checkerboardCenteredCornerSupport
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul hcard hcard

theorem disjoint_checkerboardCenteredCornerSupport_of_lt {r s : ℤ} (hr : 0 ≤ r)
    (hrs : r + 1 < s) :
    Disjoint (checkerboardCenteredCornerSupport r) (checkerboardCenteredCornerSupport s) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a, ha, hap⟩ := Finset.mem_image.mp hp
  obtain ⟨b, hb, hbp⟩ := Finset.mem_image.mp hq
  have hab := evenDiagonalFace_injective (hap.trans hbp.symm)
  subst b
  have ha' := mem_checkerboardCornerCoordinates.mp (Finset.mem_product.mp ha).1
  have hb' := mem_checkerboardCornerCoordinates.mp (Finset.mem_product.mp hb).1
  omega

theorem evenDiagonalFace_add_mem_checkerboardCenteredCornerSupport {r : ℤ} {c p : ℤ × ℤ}
    (hc : c ∈ checkerboardDualCorners (2 * r)) (hp : IsCellCorner p c) :
    evenDiagonalFace ((-r, -r) + p) ∈ checkerboardCenteredCornerSupport r := by
  simp only [checkerboardDualCorners, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hc
  simp only [IsCellCorner] at hp
  apply Finset.mem_image_of_mem _
  simp only [Finset.mem_product, mem_checkerboardCornerCoordinates, Prod.fst_add, Prod.snd_add]
  exact ⟨by omega, by omega⟩

/-- One spin value on the centred corner support isolates the four omitted
vertices in translated odd-cell coordinates. -/
theorem not_dualOpenStep_of_checkerboardCenteredCornerSupport {r : ℤ}
    {σ : (ℤ × ℤ) → Bool} {spin : Bool}
    (hσ : ∀ p ∈ checkerboardCenteredCornerSupport r, σ p = spin)
    {c a : ℤ × ℤ} (hc : c ∈ checkerboardDualCorners (2 * r)) :
    ¬ DualOpenStep (fun p => σ (evenDiagonalFace ((-r, -r) + p))) a c :=
  not_dualOpenStep_of_checkerboardDualCorners
    (fun _ hd _ hp => hσ _ (evenDiagonalFace_add_mem_checkerboardCenteredCornerSupport hd hp)) hc

private theorem dualOpenStep_east_checkerboardOverwrite {n x y : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} (hx : -1 ≤ x) (hx' : x < n) (hy : 0 ≤ y) (hy' : y < n) :
    DualOpenStep (checkerboardOverwrite n phase σ) (x, y) (x + 1, y) := by
  refine ⟨Or.inl (by simp), (x + 1, y), (x + 1, y + 1), ?_, ?_, ?_, ?_, ?_⟩
  · simp [IsCellCorner]
  · simp [IsCellCorner]
  · simp [IsCellCorner]
  · simp [IsCellCorner]
  exact checkerboardOverwrite_ne_of_adjacent (by rw [mem_checkerboardSquare]; dsimp; omega)
    (by rw [mem_checkerboardSquare]; dsimp; omega) (by rw [adjacent_iff_coords]; simp)

private theorem dualOpenStep_north_checkerboardOverwrite {n x y : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} (hx : 0 ≤ x) (hx' : x < n) (hy : -1 ≤ y) (hy' : y < n) :
    DualOpenStep (checkerboardOverwrite n phase σ) (x, y) (x, y + 1) := by
  refine ⟨Or.inr (Or.inr (Or.inl (by simp))), (x, y + 1), (x + 1, y + 1), ?_, ?_, ?_, ?_, ?_⟩
  · simp [IsCellCorner]
  · simp [IsCellCorner]
  · simp [IsCellCorner]
  · simp [IsCellCorner]
  exact checkerboardOverwrite_ne_of_adjacent (by rw [mem_checkerboardSquare]; dsimp; omega)
    (by rw [mem_checkerboardSquare]; dsimp; omega) (by rw [adjacent_iff_coords]; simp)

/-- An open step whose two dual vertices belong to the chosen region. -/
def checkerboardDualRegionStep (n : ℤ) (σ : (ℤ × ℤ) → Bool) (v w : ℤ × ℤ) : Prop :=
  v ∈ checkerboardDualRegion n ∧ w ∈ checkerboardDualRegion n ∧ DualOpenStep σ v w

private theorem checkerboardDualRegionStep_east {n x y : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} (hx : -1 ≤ x) (hx' : x < n) (hy : 0 ≤ y) (hy' : y < n) :
    checkerboardDualRegionStep n (checkerboardOverwrite n phase σ) (x, y) (x + 1, y) :=
  ⟨mem_checkerboardDualRegion.mpr (Or.inl ⟨⟨hx, by omega⟩, hy, hy'⟩),
    mem_checkerboardDualRegion.mpr (Or.inl ⟨⟨by omega, by omega⟩, hy, hy'⟩),
    dualOpenStep_east_checkerboardOverwrite hx hx' hy hy'⟩

private theorem checkerboardDualRegionStep_north {n x y : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} (hx : 0 ≤ x) (hx' : x < n) (hy : -1 ≤ y) (hy' : y < n) :
    checkerboardDualRegionStep n (checkerboardOverwrite n phase σ) (x, y) (x, y + 1) :=
  ⟨mem_checkerboardDualRegion.mpr (Or.inr ⟨⟨hx, hx'⟩, hy, by omega⟩),
    mem_checkerboardDualRegion.mpr (Or.inr ⟨⟨hx, hx'⟩, by omega, by omega⟩),
    dualOpenStep_north_checkerboardOverwrite hx hx' hy hy'⟩

private theorem checkerboardDualRegion_reach_east {n y : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} (hy : 0 ≤ y) (hy' : y < n) (k : ℕ) (hk : (k : ℤ) < n) :
    Relation.EqvGen (checkerboardDualRegionStep n (checkerboardOverwrite n phase σ)) (0, y) (k, y) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    simpa only [Nat.cast_succ] using Relation.EqvGen.trans _ _ _ (ih (by omega))
      (Relation.EqvGen.rel _ _ (checkerboardDualRegionStep_east (by omega) (by omega) hy hy'))

private theorem checkerboardDualRegion_reach_north {n x : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} (hx : 0 ≤ x) (hx' : x < n) (k : ℕ) (hk : (k : ℤ) < n) :
    Relation.EqvGen (checkerboardDualRegionStep n (checkerboardOverwrite n phase σ)) (x, 0) (x, k) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    simpa only [Nat.cast_succ] using Relation.EqvGen.trans _ _ _ (ih (by omega))
      (Relation.EqvGen.rel _ _ (checkerboardDualRegionStep_north hx hx' (by omega) (by omega)))

/-- After the overwrite, each dual cell of the region can reach the cell at
`(0, 0)` by open steps wholly contained in the region. -/
theorem checkerboardDualRegion_reachable {n : ℤ} {phase : Bool} {σ : (ℤ × ℤ) → Bool}
    {v : ℤ × ℤ} (hn : 0 < n) (hv : v ∈ checkerboardDualRegion n) :
    Relation.EqvGen (checkerboardDualRegionStep n (checkerboardOverwrite n phase σ)) (0, 0) v := by
  let R := checkerboardDualRegionStep n (checkerboardOverwrite n phase σ)
  have hcore {x y : ℤ} (hx : 0 ≤ x) (hx' : x < n) (hy : 0 ≤ y) (hy' : y < n) :
      Relation.EqvGen R (0, 0) (x, y) := by
    have he : Relation.EqvGen R (0, 0) ((x.toNat : ℤ), 0) :=
      checkerboardDualRegion_reach_east (by omega) hn _ (by omega)
    have hv : Relation.EqvGen R (x, 0) (x, (y.toNat : ℤ)) :=
      checkerboardDualRegion_reach_north hx hx' _ (by omega)
    rw [Int.toNat_of_nonneg hx] at he
    rw [Int.toNat_of_nonneg hy] at hv
    exact .trans _ _ _ he hv
  obtain ⟨x, y⟩ := v
  rw [mem_checkerboardDualRegion] at hv
  rcases hv with ⟨⟨hx, hx'⟩, hy, hy'⟩ | ⟨⟨hx, hx'⟩, hy, hy'⟩
  · obtain h | h | h : x = -1 ∨ (0 ≤ x ∧ x < n) ∨ x = n := by omega
    · subst x
      exact .trans _ _ _ (hcore (by omega) hn hy hy')
        (.symm _ _ (.rel _ _ (by simpa only [neg_add_cancel] using
          (checkerboardDualRegionStep_east (x := -1) (by omega) (by omega) hy hy' :
            R (-1, y) (-1 + 1, y)))))
    · exact hcore h.1 h.2 hy hy'
    · subst x
      exact .trans _ _ _ (hcore (x := n - 1) (by omega) (by omega) hy hy')
        (.rel _ _ (by simpa only [sub_add_cancel] using
          (checkerboardDualRegionStep_east (x := n - 1) (by omega) (by omega) hy hy' :
            R (n - 1, y) (n - 1 + 1, y))))
  · obtain h | h | h : y = -1 ∨ (0 ≤ y ∧ y < n) ∨ y = n := by omega
    · subst y
      exact .trans _ _ _ (hcore hx hx' (by omega) hn)
        (.symm _ _ (.rel _ _ (by simpa only [neg_add_cancel] using
          (checkerboardDualRegionStep_north (y := -1) hx hx' (by omega) (by omega) :
            R (x, -1) (x, -1 + 1)))))
    · exact hcore hx hx' h.1 h.2
    · subst y
      exact .trans _ _ _ (hcore (y := n - 1) hx hx' (by omega) (by omega))
        (.rel _ _ (by simpa only [sub_add_cancel] using
          (checkerboardDualRegionStep_north (y := n - 1) hx hx' (by omega) (by omega) :
            R (x, n - 1) (x, n - 1 + 1))))

end

end SquareIce.TorusLimit
