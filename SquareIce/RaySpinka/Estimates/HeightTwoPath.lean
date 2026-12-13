import SquareIce.RaySpinka.Estimates.CrossingComparison
import SquareIce.RaySpinka.Estimates.BlockingLoop

set_option autoImplicit false
set_option warningAsError true

/-!
# A path crossing successive annuli at height two

We prove the case of Ray–Spinka, Lemma 4.9, needed in Proposition 4.1.
We split a single path at its first and last visits to the boundary of
an even box. For the inner crossing we apply the comparison for the
absolute heights and the obstruction by a surrounding loop. For the
remaining path we repeat the argument at twice the radius.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteHeight EvenDomainPadding MaximalEvenDomain Coupling

variable {D : Finset Lattice} {z : Lattice} {q r : ℕ}

private def crosses (z : Lattice) (q r : ℕ) (x : Height01 D) : Prop :=
  ∃ i ∈ vertexBox z (2 ^ q), ∃ j ∉ vertexBox z (2 ^ (q + r)),
    DiagonalPath (fun v => v ∈ D ∧ extendHeight D x v = 2) i j

private theorem step [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (he : EvenBoundary D) (hz : EvenVertex z) {d : ℝ}
    (ha : ∀ [Fintype (Height01 (evenBox (2 ^ (q + 1))))] [Nonempty (Height01 (evenBox (2 ^ (q + 1))))],
      probability (PMF.uniformOfFintype (Height01 (evenBox (2 ^ (q + 1)))))
        {y | ¬ SurroundsAbs q y} ≤ Real.exp (-d)) (r : ℕ) :
    probability (PMF.uniformOfFintype (Height01 D)) {x | crosses z q (r + 1) x} ≤
      (1 + Real.exp (-d)) / 2 *
        probability (PMF.uniformOfFintype (Height01 D)) {x | crosses z (q + 1) r x} := by
  let E := shiftedBox z q
  obtain ⟨hE, hi, ho⟩ := shiftedBox_geometry hz q
  obtain ⟨w, hw⟩ := Finset.exists_notMem E
  let _ := height01Fintype E w hw
  let _ := NestedSearch.height_nonempty E
  let U := fun f : Lattice → Prop => ∃ i ∈ bd E, ∃ j ∉ vertexBox z (2 ^ (q + 1 + r)),
    DiagonalPath (fun v => (v ∉ E ∨ v ∈ bd E) ∧ v ∈ D ∧ f v) i j
  have h := crossing_comparison he hE (ToBoundary z (2 ^ q) E) U
    (by
      rintro f g h ⟨i, h₁, j, h₂, p⟩
      exact ⟨i, h₁, j, h₂, p.mono (fun v hv => ⟨hv.1, h v hv.1 hv.2⟩)⟩)
    (by
      rintro f g h ⟨i, h₁, j, h₂, p⟩
      exact ⟨i, h₁, j, h₂, p.mono_even (fun v hev hv =>
        ⟨hv.1, hv.2.1, h v hv.2.1 hev hv.1 hv.2.2⟩)⟩)
  refine le_trans (probability_mono ?_) (h.trans (mul_le_mul (shiftedBox_bound hz ha)
    (probability_mono ?_) (probability_nonneg _ _) (by positivity)))
  · rintro x ⟨i, h₁, j, h₂, p⟩
    rw [show q + (r + 1) = q + 1 + r by omega] at h₂
    have hj : j ∉ E := fun hv => h₂ (vertexBox_subset_vertexBox z
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right (q + 1) r)) (ho hv))
    obtain ⟨a, ha, pa⟩ := p.first hE (hi h₁) hj
    obtain ⟨b, hb, pb⟩ := p.last hE (hi h₁) hj
    exact ⟨⟨i, h₁, a, ha, pa⟩, b, hb, j, h₂, pb⟩
  · rintro x ⟨i, h₁, j, h₂, p⟩
    exact ⟨i, ho (bd_subset _ h₁), j, h₂, p.mono (fun _ hv => hv.2)⟩

private theorem dyadic_path (h : OneAnnulusEstimate) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
        EvenBoundary D → ∀ z : Lattice, EvenVertex z → ∀ q r : ℕ, 200 ≤ 2 ^ q →
        probability (PMF.uniformOfFintype (Height01 D)) {x | crosses z q r x} ≤
          Real.exp (-c * r) := by
  obtain ⟨d, hd, ha⟩ := h
  let a := (1 + Real.exp (-d)) / 2
  have ha₀ : 0 < a := by unfold a; positivity
  have ha₁ : a < 1 := by
    unfold a
    linarith only [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)]
  refine ⟨-Real.log a, neg_pos.mpr (Real.log_neg ha₀ ha₁), ?_⟩
  intro D _ _ he z hz q r hq
  induction r generalizing q with
  | zero => simpa using probability_le_one (PMF.uniformOfFintype (Height01 D)) {x | crosses z q 0 x}
  | succ r ih =>
    have hq' := hq.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ q))
    refine (step he hz (q := q) (ha q hq) r).trans ?_
    rw [Nat.cast_succ, mul_add, mul_one, add_comm (_ * (r : ℝ)), Real.exp_add,
      show Real.exp (- -Real.log a) = a by rw [neg_neg, Real.exp_log ha₀]]
    exact mul_le_mul_of_nonneg_left (ih _ hq') ha₀.le

private theorem near_even (z : Lattice) :
    ∃ w : Lattice, EvenVertex w ∧ ∀ b : ℕ, vertexBox z b ⊆ vertexBox w (b + 1) ∧
      vertexBox w b ⊆ vertexBox z (b + 1) := by
  by_cases h : EvenVertex z
  · exact ⟨z, h, fun b => ⟨vertexBox_subset_vertexBox z (Nat.le_succ b),
      vertexBox_subset_vertexBox z (Nat.le_succ b)⟩⟩
  refine ⟨east z, (evenVertex_iff_not_of_adjacent
    (coloringAdjacent_symm (show ColoringAdjacent z (east z) from Or.inl rfl))).mpr h, ?_⟩
  intro b
  constructor <;> intro v hv <;>
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, east, Nat.cast_add, Nat.cast_one] at hv ⊢ <;>
    omega

/-- We move the centre by at most one lattice step and enlarge the inner
radius to a power of two. We lose at most three dyadic scales. -/
theorem heightTwoCrossing (h : OneAnnulusEstimate) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
        EvenBoundary D → ∀ (z : Lattice) (b r : ℕ), 100 ≤ b → 6 ≤ r →
        probability (PMF.uniformOfFintype (Height01 D)) {y | CrossesAtTwo y z b r} ≤
          Real.exp (-d * r) := by
  obtain ⟨d, hd, hpath⟩ := dyadic_path h
  refine ⟨d / 2, by positivity, ?_⟩
  intro D _ _ he z b r hb hr
  obtain ⟨w, hw, hs⟩ := near_even z
  let q := Nat.log 2 b + 2
  have hi : 200 ≤ 2 ^ q ∧ b + 1 ≤ 2 ^ q := by
    have h' := Nat.lt_pow_succ_log_self Nat.one_lt_two b
    unfold q
    rw [pow_succ]
    omega
  have ho : 2 ^ (q + (r - 3)) + 1 ≤ 2 ^ r * b := by
    have hk : 2 ^ (q + (r - 3)) ≤ 2 ^ (r - 1) * b := by
      rw [show q + (r - 3) = r - 1 + Nat.log 2 b by unfold q; omega, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
    have hp : 0 < 2 ^ (r - 1) * b := Nat.mul_pos (by positivity) (by omega)
    rw [show 2 ^ r * b = 2 ^ (r - 1) * b * 2 by
      rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]]
    omega
  refine le_trans (probability_mono ?_) ((hpath D he w hw q (r - 3) hi.1).trans ?_)
  · intro x hx
    obtain ⟨i, hi', j, hj, p⟩ := CrossesAtTwo.path hx
    refine ⟨i, vertexBox_subset_vertexBox w hi.2 ((hs b).1 hi'), j, ?_, p⟩
    exact fun h' => hj (vertexBox_subset_vertexBox z ho ((hs _).2 h'))
  · rw [Real.exp_le_exp, Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hr' : 6 ≤ (r : ℝ) := by exact_mod_cast hr
    linarith only [mul_le_mul_of_nonneg_left hr' hd.le]

end SquareIce.RaySpinka.SelectedZero
