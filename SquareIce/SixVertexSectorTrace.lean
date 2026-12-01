import SquareIce.SixVertexRowTrace
import Mathlib.Analysis.Matrix.Spectrum

set_option warningAsError true

/-!
# Transfer matrix at a fixed number of up arrows

We restrict the row transfer matrix to one up-arrow count and identify its
trace with the partition function at that count, including the finite
rectangle with periodic boundary conditions in both directions. This is a
finite-torus companion to Duminil-Copin, Karrila, Manolescu and Oulamara,
DOI 10.4171/jems/1436, Theorem 1.6, not its cylindrical partition function:
that theorem has different boundary conditions. No cylindrical partition
function identification, width limit, or quadratic free-energy estimate is
claimed here. For the transfer-matrix mechanism see also Duminil-Copin,
Kozlowski, Krachun, Manolescu and Tikhonovskaia, arXiv:2012.11675.
-/

open Finset Matrix Filter
open scoped BigOperators Topology
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

noncomputable section

/-- Row states with exactly `k` up arrows. -/
abbrev RowSector (N k : ℕ) := {x : Finset (Fin N) // x.card = k}

/-- The block of the transfer matrix with `k` up arrows. -/
def sectorTransferMatrix (N k : ℕ) (c : ℝ) : Matrix (RowSector N k) (RowSector N k) ℝ :=
  (transferMatrix N c).submatrix Subtype.val Subtype.val

/-- The partition function at a prescribed up-arrow count in the first row. -/
def sectorPartition (c : ℝ) (N m k : ℕ) : ℝ := by
  classical
  exact ∑ ω : ArrowConfig N (m + 1),
    (if (stateRows ω.vert 0).card = k then 1 else 0) * w6V1 c ω

theorem stateRows_card_eq_of_ice {N m : ℕ} {ω : ArrowConfig N (m + 1)}
    (hω : ω.IceRule) (j : Fin (m + 1)) : (stateRows ω.vert j).card = (stateRows ω.vert 0).card := by
  cases N with
  | zero => simp [stateRows]
  | succ n =>
    have hrow (j : Fin (m + 1)) :
        (stateRows ω.vert (prv j)).card = (stateRows ω.vert j).card := by
      apply Flux.card_eq (h := fun i => ω.horiz (i, j))
      intro i
      have h := (inDegree_eq_two_iff (ω.left (i, j)) (ω.right (i, j))
        (ω.below (i, j)) (ω.above (i, j))).mp (hω (i, j))
      simpa only [decide_mem_stateRows, ArrowConfig.left, ArrowConfig.right,
        ArrowConfig.below, ArrowConfig.above] using h
    induction j using Fin.induction with
    | zero => rfl
    | succ i hi =>
        have ih := hrow i.succ
        rw [prv_succ] at ih
        exact ih.symm.trans hi

private theorem w6V1_zero_of_not_ice {N M : ℕ} (c : ℝ) {ω : ArrowConfig N M}
    (hω : ¬ ω.IceRule) : w6V1 c ω = 0 := by
  classical
  obtain ⟨v, hv⟩ := not_forall.mp hω
  apply Eq.trans (w6V1_eq_prod c ω)
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  unfold localWeight
  have hnone : vertexType? (ω.left v) (ω.right v) (ω.below v) (ω.above v) = none := by
    have h := mt (inDegree_eq_two_iff_isSome (ω.left v) (ω.right v)
      (ω.below v) (ω.above v)).mpr hv
    cases ht : vertexType? (ω.left v) (ω.right v) (ω.below v) (ω.above v) <;> simp_all
  rw [hnone]

/-- The prescribed count holds at each row of every contributing
configuration, and the resulting sum is exactly the trace of the block. -/
theorem sectorPartition_eq_trace {N : ℕ} (hN : 0 < N) (c : ℝ) (m k : ℕ) :
    sectorPartition c N m k = Matrix.trace (sectorTransferMatrix N k c ^ (m + 1)) := by
  classical
  let Φ (x : Fin (m + 1) → Finset (Fin N)) : ℝ := if ∀ j, (x j).card = k then 1 else 0
  have hw : sectorPartition c N m k = ∑ ω : ArrowConfig N (m + 1),
      Φ (stateRows ω.vert) * w6V1 c ω := by
    unfold sectorPartition
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hω : ω.IceRule
    · have h := stateRows_card_eq_of_ice hω
      have hiff : (∀ j, (stateRows ω.vert j).card = k) ↔ (stateRows ω.vert 0).card = k :=
        ⟨fun he => he 0, fun he j => (h j).trans he⟩
      simp only [Φ, hiff]
    · simp [w6V1_zero_of_not_ice c hω]
  rw [hw, sum_weight_mul]
  simp_rw [rowSum_eq_transferMatrix hN]
  let p (x : Fin (m + 1) → Finset (Fin N)) : Prop := ∀ j, (x j).card = k
  let e : {x : Fin (m + 1) → Finset (Fin N) // p x} ≃ (Fin (m + 1) → RowSector N k) :=
    { toFun := fun x j => ⟨x.1 j, x.2 j⟩
      invFun := fun x => ⟨fun j => (x j).1, fun j => (x j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let F (x : Fin (m + 1) → Finset (Fin N)) :=
    ∏ j, transferMatrix N c (x (prv j)) (x j)
  calc
    _ = ∑ x : Fin (m + 1) → Finset (Fin N), if p x then F x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : p x <;> simp [Φ, F, p] at hx ⊢
    _ = ∑ x : {x : Fin (m + 1) → Finset (Fin N) // p x}, F x.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun _ => Finset.mem_filter.trans (by simp)) F
    _ = ∑ x : Fin (m + 1) → RowSector N k,
        ∏ j, sectorTransferMatrix N k c (x (prv j)) (x j) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = Matrix.trace (sectorTransferMatrix N k c ^ (m + 1)) := by
      rw [trace_pow_succ_eq_sum_chain]
      exact Finset.sum_congr rfl (fun x _ => prod_prv_eq_prod_nxt _ x)

theorem rowSector_nonempty {N k : ℕ} (hk : k ≤ N) : Nonempty (RowSector N k) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (by simpa using hk)
  exact ⟨⟨x, hx⟩⟩

theorem sectorTransferMatrix_isHermitian (N k : ℕ) (c : ℝ) :
    (sectorTransferMatrix N k c).IsHermitian :=
  (transferMatrix_isHermitian (N := N) (c := c)).submatrix Subtype.val

private theorem trace_pow_eq_eigenvalue_sum {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (m : ℕ) :
    Matrix.trace (A ^ m) = ∑ i, hA.eigenvalues i ^ m := by
  let U := hA.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U
  have h : A = F (Matrix.diagonal hA.eigenvalues) := by
    simpa only [F, U, RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
  rw [show A ^ m = F (Matrix.diagonal hA.eigenvalues ^ m) from
    (congrArg (fun B : Matrix I I ℝ => B ^ m) h).trans (map_pow F _ _).symm]
  rw [Matrix.diagonal_pow]
  change (Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U
    (Matrix.diagonal (hA.eigenvalues ^ m))).trace = _
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.trace_diagonal]
  rfl

/-- The largest absolute eigenvalue of the nonempty sector block. -/
def sectorSpectralRadius (N k : ℕ) (c : ℝ) [Nonempty (RowSector N k)] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |(sectorTransferMatrix_isHermitian N k c).eigenvalues i|

/-- At fixed width, both parities of the periodic length have the same
exponential rate. For odd powers we retain just the diagonal terms in
one more multiplication of the preceding even power. -/
theorem sectorPartition_bounds {N k : ℕ} (hN : 0 < N) (c : ℝ) (hc : 0 ≤ c)
    [Nonempty (RowSector N k)] (m : ℕ) :
    let ρ := sectorSpectralRadius N k c
    2 ≤ ρ ∧
      2 * ρ ^ m ≤ sectorPartition c N m k ∧
      sectorPartition c N m k ≤ (Fintype.card (RowSector N k) : ℝ) * ρ ^ (m + 1) := by
  let ρ := sectorSpectralRadius N k c
  let A := sectorTransferMatrix N k c
  let hA := sectorTransferMatrix_isHermitian N k c
  let d : ℝ := Fintype.card (RowSector N k)
  have hd : 0 < d := by
    change 0 < (Fintype.card (RowSector N k) : ℝ)
    exact_mod_cast (Fintype.card_pos (α := RowSector N k))
  have hdiag (i : RowSector N k) : A i i = 2 :=
    transferMatrix_apply_self c i.1
  have hA₀ (i j : RowSector N k) : 0 ≤ A i j :=
    transferMatrix_nonneg hc i.1 j.1
  have hρi (i : RowSector N k) : |hA.eigenvalues i| ≤ ρ := by
    exact Finset.le_sup' (fun j : RowSector N k => |hA.eigenvalues j|) (Finset.mem_univ i)
  have hρ : 2 ≤ ρ := by
    apply le_of_mul_le_mul_right _ hd
    calc
      2 * d = A.trace := by simp [Matrix.trace, hdiag, d, mul_comm]
      _ = ∑ i, hA.eigenvalues i := hA.trace_eq_sum_eigenvalues
      _ ≤ ∑ _ : RowSector N k, ρ :=
        Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hρi i)
      _ = ρ * d := by simp [d, mul_comm]
  have hup (l : ℕ) : (A ^ l).trace ≤ d * ρ ^ l := by
    rw [trace_pow_eq_eigenvalue_sum hA]
    calc
      _ ≤ ∑ _ : RowSector N k, ρ ^ l := Finset.sum_le_sum fun i _ => by
        calc
          _ ≤ |hA.eigenvalues i ^ l| := le_abs_self _
          _ = |hA.eigenvalues i| ^ l := abs_pow _ _
          _ ≤ ρ ^ l := pow_le_pow_left₀ (abs_nonneg _) (hρi i) _
      _ = _ := by simp [d]
  have heven (l : ℕ) (hl : Even l) : ρ ^ l ≤ (A ^ l).trace := by
    rw [trace_pow_eq_eigenvalue_sum hA]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      Finset.univ_nonempty (fun i : RowSector N k => |hA.eigenvalues i|)
    change ρ = |hA.eigenvalues i| at hi
    rw [hi, hl.pow_abs]
    exact Finset.single_le_sum (fun j _ => hl.pow_nonneg (hA.eigenvalues j)) (Finset.mem_univ i)
  have hnext (l : ℕ) : 2 * (A ^ l).trace ≤ (A ^ (l + 1)).trace := by
    rw [pow_succ, Matrix.trace, Matrix.trace, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    have hs := Finset.single_le_sum (f := fun j => (A ^ l) i j * A j i)
      (fun j _ => mul_nonneg (Matrix.pow_apply_nonneg hA₀ l i j) (hA₀ j i)) (Finset.mem_univ i)
    simpa only [hdiag, mul_comm] using hs
  change 2 ≤ ρ ∧ 2 * ρ ^ m ≤ _ ∧ _ ≤ d * ρ ^ (m + 1)
  rw [sectorPartition_eq_trace hN]
  refine ⟨hρ, ?_, hup _⟩
  rcases Nat.even_or_odd m with hm | hm
  · exact (mul_le_mul_of_nonneg_left (heven m hm) (by norm_num)).trans (hnext m)
  · have hm' : Even (m + 1) := by
      obtain ⟨j, hj⟩ := hm
      exact ⟨j + 1, by omega⟩
    calc
      2 * ρ ^ m ≤ ρ ^ m * ρ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left hρ (pow_nonneg (by linarith) _)
      _ = ρ ^ (m + 1) := (pow_succ ρ m).symm
      _ ≤ _ := heven _ hm'

/-- The spectral radius of the nonempty block is its largest real
eigenvalue, as used in the free-energy formula. -/
theorem sectorSpectralRadius_isGreatest_eigenvalue {N k : ℕ} (hN : 0 < N)
    (c : ℝ) (hc : 0 ≤ c) [Nonempty (RowSector N k)] :
    IsGreatest (Set.range (sectorTransferMatrix_isHermitian N k c).eigenvalues)
      (sectorSpectralRadius N k c) := by
  let eig := (sectorTransferMatrix_isHermitian N k c).eigenvalues
  let ρ := sectorSpectralRadius N k c
  let d : ℝ := Fintype.card (RowSector N k)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (RowSector N k))
    eig Finset.univ_nonempty
  let L := eig i
  have hmax (j : RowSector N k) : eig j ≤ L := hi j (Finset.mem_univ j)
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) (sectorPartition_bounds hN c hc 0).1
  have hL : L ≤ ρ :=
    (le_abs_self _).trans (Finset.le_sup' (fun j => |eig j|) (Finset.mem_univ i))
  have hLpos : 0 < L := by
    have hd : 0 < d := by
      change 0 < (Fintype.card (RowSector N k) : ℝ)
      exact_mod_cast (Fintype.card_pos (α := RowSector N k))
    have hb : 2 * d ≤ L * d := calc
      _ = Matrix.trace (sectorTransferMatrix N k c) := by
        simp [Matrix.trace, sectorTransferMatrix, d, mul_comm]
      _ = ∑ j, eig j := (sectorTransferMatrix_isHermitian N k c).trace_eq_sum_eigenvalues
      _ ≤ ∑ _ : RowSector N k, L := Finset.sum_le_sum (fun j _ => hmax j)
      _ = _ := by simp [d, mul_comm]
    exact lt_of_lt_of_le (by norm_num) (le_of_mul_le_mul_right hb hd)
  have he : L = ρ := by
    by_contra hne
    have hq : L / ρ < 1 := (div_lt_one hρ).mpr (lt_of_le_of_ne hL hne)
    have hp (m : ℕ) : (2 : ℝ) ≤ (d * L) * ((L / ρ) ^ 2) ^ m := by
      have h₁ := (sectorPartition_bounds (k := k) hN c hc (2 * m)).2.1
      rw [sectorPartition_eq_trace hN, trace_pow_eq_eigenvalue_sum (sectorTransferMatrix_isHermitian N k c)] at h₁
      have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
      have h₂ : ∑ j, eig j ^ (2 * m + 1) ≤ d * L ^ (2 * m + 1) := by
        calc
          _ ≤ ∑ _ : RowSector N k, L ^ (2 * m + 1) :=
            Finset.sum_le_sum (fun j _ => ho.pow_le_pow.mpr (hmax j))
          _ = _ := by simp [d]
      have h := h₁.trans h₂
      apply (le_div_iff₀ (pow_pos hρ (2 * m))).mpr at h
      rw [pow_succ L, ← mul_assoc, mul_right_comm, mul_div_assoc, ← div_pow, pow_mul] at h
      exact h
    have hq₀ : 0 ≤ L / ρ := div_nonneg hLpos.le hρ.le
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq₀ 2)
      (pow_lt_one₀ hq₀ hq (by decide : (2 : ℕ) ≠ 0))).const_mul (d * L)
    have hzero : Tendsto (fun m : ℕ => (d * L) * ((L / ρ) ^ 2) ^ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht
    have := ge_of_tendsto hzero (Filter.Eventually.of_forall hp)
    norm_num at this
  refine ⟨⟨i, he⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (hmax j).trans he.le

/-- The limit as the periodic length tends to infinity at fixed positive
width and a feasible up-arrow count. -/
theorem tendsto_sectorPartition_log_density {N k : ℕ} (hN : 0 < N) (c : ℝ) (hc : 0 ≤ c)
    [Nonempty (RowSector N k)] :
    Tendsto (fun m : ℕ => Real.log (sectorPartition c N m k) / ((N : ℝ) * ((m : ℝ) + 1)))
      atTop (𝓝 (Real.log (sectorSpectralRadius N k c) / (N : ℝ))) := by
  let ρ := sectorSpectralRadius N k c
  let d : ℝ := Fintype.card (RowSector N k)
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) (sectorPartition_bounds hN c hc 0).1
  have hd : 0 < d := by
    change 0 < (Fintype.card (RowSector N k) : ℝ)
    exact_mod_cast (Fintype.card_pos (α := RowSector N k))
  have hlim (a : ℝ) : Tendsto (fun m : ℕ => a / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) a).comp
      (tendsto_add_atTop_nat 1)
    change Tendsto (fun m : ℕ => a / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hl := (tendsto_const_nhds (x := Real.log ρ)).add (hlim (Real.log 2 - Real.log ρ))
  have hu := (tendsto_const_nhds (x := Real.log ρ)).add (hlim (Real.log d))
  have hseq : Tendsto (fun m : ℕ => Real.log (sectorPartition c N m k) / ((m : ℝ) + 1))
      atTop (𝓝 (Real.log ρ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [add_zero] using hl)
      (by simpa only [add_zero] using hu) ?_ ?_
    · intro m
      have hm : 0 < (m : ℝ) + 1 := by positivity
      have hl' := Real.log_le_log (mul_pos (by norm_num) (pow_pos hρ m))
        (sectorPartition_bounds hN c hc m).2.1
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hρ.ne'), Real.log_pow] at hl'
      apply (le_div_iff₀ hm).mpr
      rw [add_mul, div_mul_cancel₀ _ hm.ne']
      linarith
    · intro m
      have hm : 0 < (m : ℝ) + 1 := by positivity
      have hpos : 0 < sectorPartition c N m k :=
        (mul_pos (by norm_num) (pow_pos hρ m)).trans_le (sectorPartition_bounds hN c hc m).2.1
      have hu' := Real.log_le_log hpos (sectorPartition_bounds hN c hc m).2.2
      rw [Real.log_mul hd.ne' (pow_ne_zero _ hρ.ne'), Real.log_pow, Nat.cast_add, Nat.cast_one] at hu'
      apply (div_le_iff₀ hm).mpr
      rw [add_mul, div_mul_cancel₀ _ hm.ne']
      linarith
  simpa only [div_div, mul_comm] using hseq.div_const (N : ℝ)

/-- At fixed width the normalized log partition ratio is the difference of
the sector log spectral radii, divided by the width. -/
theorem tendsto_sectorPartition_log_ratio {N k j : ℕ} (hN : 0 < N) (c : ℝ) (hc : 0 ≤ c)
    [Nonempty (RowSector N k)] [Nonempty (RowSector N j)] :
    Tendsto (fun m : ℕ => Real.log (sectorPartition c N m k / sectorPartition c N m j) /
      ((N : ℝ) * ((m : ℝ) + 1))) atTop
      (𝓝 ((Real.log (sectorSpectralRadius N k c) - Real.log (sectorSpectralRadius N j c)) / N)) := by
  have hp {i : ℕ} [Nonempty (RowSector N i)] (m : ℕ) : 0 < sectorPartition c N m i := by
    have h := sectorPartition_bounds (k := i) hN c hc m
    have hr : 0 < sectorSpectralRadius N i c := lt_of_lt_of_le (by norm_num) h.1
    exact (mul_pos (by norm_num) (pow_pos hr m)).trans_le h.2.1
  have he (m : ℕ) : Real.log (sectorPartition c N m k / sectorPartition c N m j) =
      Real.log (sectorPartition c N m k) - Real.log (sectorPartition c N m j) :=
    Real.log_div (hp m).ne' (hp m).ne'
  simp_rw [he, sub_div]
  exact (tendsto_sectorPartition_log_density (k := k) hN c hc).sub
    (tendsto_sectorPartition_log_density (k := j) hN c hc)

end

end SquareIce.Environment.Torus.SixVertexRowTrace
