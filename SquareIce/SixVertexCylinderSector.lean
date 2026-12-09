import SquareIce.SixVertexSectorTrace

set_option warningAsError true

/-!
# Six-vertex partition functions on a cylinder

We count the arrow configurations used in the inner limit of Duminil-Copin,
Karrila, Manolescu and Oulamara (DOI 10.4171/JEMS/1436, Theorem 1.6). The
cylinder is periodic horizontally and has free top and bottom arrow states.
A cylinder of `m + 1` rows of faces has `m` rows of degree-four vertices.
The up-arrow count `k` corresponds to unbalance `k - N / 2` at even width `N`.
-/

open Finset Matrix Filter
open scoped BigOperators Topology

namespace SquareIce.Environment.Torus.SixVertexRowTrace

noncomputable section

/-- The vertical arrow states and the horizontal arrows on the cylinder. -/
abbrev CylinderSectorConfig (N m k : ℕ) :=
  (Fin (m + 1) → RowSector N k) × (Fin m → Fin N → Bool)

/-- The ice rule at every degree-four vertex of the cylinder. -/
def CylinderSectorConfig.IceRule {N m k : ℕ} (ω : CylinderSectorConfig N m k) : Prop :=
  ∀ j : Fin m, Flux (ω.1 j.castSucc).1 (ω.1 j.succ).1 (ω.2 j)

instance {N m k : ℕ} (ω : CylinderSectorConfig N m k) : Decidable ω.IceRule := by
  unfold CylinderSectorConfig.IceRule
  infer_instance

/-- The product of local weights at the degree-four vertices. -/
def cylinderSectorWeight {N m k : ℕ} (c : ℝ) (ω : CylinderSectorConfig N m k) : ℝ :=
  ∏ j : Fin m, rowWeight c (ω.1 j.castSucc).1 (ω.1 j.succ).1 (ω.2 j)

/-- The partition function with free top and bottom and `k` up arrows. -/
def cylinderSectorPartition (c : ℝ) (N m k : ℕ) : ℝ :=
  ∑ ω : CylinderSectorConfig N m k, cylinderSectorWeight c ω

/-- At square ice the cylinder partition function counts configurations. -/
theorem cylinderSectorPartition_one (N m k : ℕ) :
    cylinderSectorPartition 1 N m k =
      (Nat.card {ω : CylinderSectorConfig N m k // ω.IceRule} : ℝ) := by
  classical
  let F : Fintype {ω : CylinderSectorConfig N m k // ω.IceRule} := Fintype.ofFinite _
  rw [@Nat.card_eq_fintype_card _ F]
  unfold cylinderSectorPartition
  simp only [cylinderSectorWeight, rowWeight_eq, one_pow, Finset.prod_ite_zero, Finset.mem_univ,
    forall_const, Finset.prod_const_one]
  rw [← Finset.sum_filter]
  change (∑ ω ∈ Finset.univ.filter (fun ω : CylinderSectorConfig N m k => ω.IceRule),
    (1 : ℝ)) = _
  rw [Finset.sum_subtype _ (F := F) (p := fun ω : CylinderSectorConfig N m k => ω.IceRule)
    (fun _ => by simp)]
  simp

private theorem sum_entries_pow_eq_sum_chain {S R : Type*}
    [Fintype S] [DecidableEq S] [CommSemiring R] (A : Matrix S S R) (m : ℕ) :
    (∑ a, ∑ b, (A ^ m) a b) =
      ∑ x : Fin (m + 1) → S, ∏ j : Fin m, A (x j.castSucc) (x j.succ) := by
  cases m with
  | zero =>
      rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
      simp [Matrix.one_apply]
  | succ m =>
      simp only [pow_succ_apply_chain]
      rw [Finset.sum_comm (f := fun a b => ∑ x : Fin (m + 1) → S,
        if x 0 = a then (∏ j : Fin m, A (x j.castSucc) (x j.succ)) * A (x (Fin.last m)) b else 0)]
      -- We sum over the bottom state and adjoin the top state to the chain.
      rw [← Equiv.sum_comp (M := R) (Fin.snocEquiv fun _ : Fin (m + 2) => S), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx (i : Fin m) : (Fin.snoc x b : Fin (m + 2) → S) i.castSucc.succ = x i.succ := by
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
      simp [Finset.sum_ite_eq, Fin.prod_univ_castSucc, hx, Fin.snocEquiv]

/-- With both end states free, we sum all entries of the transfer-matrix power. -/
theorem cylinderSectorPartition_eq_sum_entries {N : ℕ} (hN : 0 < N) (c : ℝ) (m k : ℕ) :
    cylinderSectorPartition c N m k = ∑ a, ∑ b, (sectorTransferMatrix N k c ^ m) a b := by
  classical
  rw [sum_entries_pow_eq_sum_chain]
  unfold cylinderSectorPartition
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold cylinderSectorWeight
  have h := Finset.sum_prod_piFinset (univ : Finset (Fin N → Bool))
    (fun j : Fin m => rowWeight c (x j.castSucc).1 (x j.succ).1)
  rw [Fintype.piFinset_univ] at h
  change (∑ H : Fin m → Fin N → Bool, ∏ j : Fin m,
    rowWeight c (x j.castSucc).1 (x j.succ).1 (H j)) = _
  refine h.trans (Finset.prod_congr rfl fun j _ => ?_)
  exact rowSum_eq_transferMatrix hN c (x j.castSucc).1 (x j.succ).1

/-- The fixed-width exponential rate is the same with free and periodic ends.
The two multiplicative constants are independent of the cylinder height. -/
theorem cylinderSectorPartition_bounds {N k : ℕ} (hN : 0 < N) (c : ℝ) (hc : 0 ≤ c)
    [Nonempty (RowSector N k)] (m : ℕ) :
    let ρ := sectorSpectralRadius N k c
    let d : ℝ := Fintype.card (RowSector N k)
    2 / ρ * ρ ^ m ≤ cylinderSectorPartition c N m k ∧
      cylinderSectorPartition c N m k ≤ d ^ 3 * ρ ^ m := by
  classical
  let A := sectorTransferMatrix N k c
  let ρ := sectorSpectralRadius N k c
  let d : ℝ := Fintype.card (RowSector N k)
  have hd : 1 ≤ d := by
    change 1 ≤ (Fintype.card (RowSector N k) : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := RowSector N k)))
  have hρ2 : 2 ≤ ρ := (sectorPartition_bounds hN c hc 0).1
  have hρ : 0 < ρ := by linarith
  have h₀ (n : ℕ) (i j : RowSector N k) : 0 ≤ (A ^ n) i j :=
    Matrix.pow_apply_nonneg (A := A) (fun u v => transferMatrix_nonneg hc u.1 v.1) n i j
  have hsym (i j : RowSector N k) : (A ^ m) j i = (A ^ m) i j := by
    have h := ((sectorTransferMatrix_isHermitian N k c).pow m).apply i j
    simpa using h
  have htrace (n : ℕ) : (A ^ n).trace ≤ d * ρ ^ n := by
    cases n with
    | zero => simp [Matrix.trace, d]
    | succ n =>
        rw [← sectorPartition_eq_trace hN]
        exact (sectorPartition_bounds hN c hc n).2.2
  have hentry (i j : RowSector N k) : (A ^ m) i j ≤ d * ρ ^ m := by
    have h : (A ^ m) i j ^ 2 ≤ (A ^ (m + m)).trace := calc
      _ ≤ ((A ^ m) * (A ^ m)) i i := by
        rw [Matrix.mul_apply]
        have h := Finset.single_le_sum (f := fun v => (A ^ m) i v * (A ^ m) v i)
          (fun v _ => mul_nonneg (h₀ m i v) (h₀ m v i)) (Finset.mem_univ j)
        simpa only [hsym i j, sq] using h
      _ ≤ _ := by
        rw [← pow_add, Matrix.trace]
        exact Finset.single_le_sum (f := fun v => (A ^ (m + m)) v v)
          (fun v _ => h₀ (m + m) v v) (Finset.mem_univ i)
    have hsq : (A ^ m) i j ^ 2 ≤ (d * ρ ^ m) ^ 2 := calc
      _ ≤ d * ρ ^ (m + m) := h.trans (htrace (m + m))
      _ ≤ _ := by
        rw [pow_add, mul_pow, sq (ρ ^ m)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (by linarith : 0 ≤ d) (sub_nonneg.mpr hd)])
          (mul_nonneg (pow_nonneg hρ.le m) (pow_nonneg hρ.le m))
    exact (sq_le_sq₀ (h₀ m i j) (mul_nonneg (by linarith) (pow_nonneg hρ.le m))).mp hsq
  change 2 / ρ * ρ ^ m ≤ _ ∧ _ ≤ d ^ 3 * ρ ^ m
  rw [cylinderSectorPartition_eq_sum_entries hN]
  refine ⟨?_, ?_⟩
  · have hdiag : (A ^ m).trace ≤ ∑ i, ∑ j, (A ^ m) i j := by
      exact Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (fun j _ => h₀ m i j) (Finset.mem_univ i)
    refine le_trans ?_ hdiag
    cases m with
    | zero =>
        simpa [Matrix.trace, d] using ((div_le_one hρ).2 hρ2).trans hd
    | succ m =>
        rw [← sectorPartition_eq_trace hN]
        have he : 2 / ρ * ρ ^ (m + 1) = 2 * ρ ^ m := by
          rw [pow_succ, div_mul_eq_mul_div₀, ← mul_assoc, mul_div_cancel_right₀ _ hρ.ne']
        rw [he]
        exact (sectorPartition_bounds hN c hc m).2.1
  · calc
      _ ≤ ∑ _ : RowSector N k, ∑ _ : RowSector N k, d * ρ ^ m :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change d * (d * (d * ρ ^ m)) = d ^ 3 * ρ ^ m
        ring

/-- The inner limit in DCKMO Theorem 1.6 at fixed width and up-arrow count. -/
theorem tendsto_cylinderSectorPartition_log_density {N k : ℕ} (hN : 0 < N)
    (c : ℝ) (hc : 0 ≤ c) [Nonempty (RowSector N k)] :
    Tendsto (fun m : ℕ => Real.log (cylinderSectorPartition c N m k) /
      ((N : ℝ) * ((m : ℝ) + 1))) atTop
      (𝓝 (Real.log (sectorSpectralRadius N k c) / (N : ℝ))) := by
  let ρ := sectorSpectralRadius N k c
  let d : ℝ := Fintype.card (RowSector N k)
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) (sectorPartition_bounds hN c hc 0).1
  have hd : 0 < d := by
    change 0 < (Fintype.card (RowSector N k) : ℝ)
    exact_mod_cast (Fintype.card_pos (α := RowSector N k))
  have hlim (a : ℝ) : Tendsto (fun m : ℕ => a / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) a).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun m : ℕ => a / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hl := (tendsto_const_nhds (x := Real.log ρ)).add
    (hlim (Real.log (2 / ρ) - Real.log ρ))
  have hu := (tendsto_const_nhds (x := Real.log ρ)).add (hlim (Real.log (d ^ 3) - Real.log ρ))
  have hseq : Tendsto (fun m : ℕ => Real.log (cylinderSectorPartition c N m k) / ((m : ℝ) + 1))
      atTop (𝓝 (Real.log ρ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [add_zero] using hl)
      (by simpa only [add_zero] using hu) ?_ ?_
    · intro m
      have hm : 0 < (m : ℝ) + 1 := by positivity
      have hp : 0 < 2 / ρ := div_pos (by norm_num) hρ
      have h := Real.log_le_log (mul_pos hp (pow_pos hρ m))
        (cylinderSectorPartition_bounds hN c hc m).1
      rw [Real.log_mul hp.ne' (pow_ne_zero _ hρ.ne'), Real.log_pow] at h
      apply (le_div_iff₀ hm).mpr
      rw [add_mul, div_mul_cancel₀ _ hm.ne']
      linarith
    · intro m
      have hm : 0 < (m : ℝ) + 1 := by positivity
      have hpos : 0 < cylinderSectorPartition c N m k :=
        (mul_pos (div_pos (by norm_num) hρ) (pow_pos hρ m)).trans_le
          (cylinderSectorPartition_bounds hN c hc m).1
      have h := Real.log_le_log hpos (cylinderSectorPartition_bounds hN c hc m).2
      rw [Real.log_mul (pow_ne_zero _ hd.ne') (pow_ne_zero _ hρ.ne'), Real.log_pow ρ m] at h
      apply (div_le_iff₀ hm).mpr
      rw [add_mul, div_mul_cancel₀ _ hm.ne']
      linarith
  simpa only [div_div, mul_comm] using hseq.div_const (N : ℝ)

/-- The fixed-width log partition ratio for two cylinder sectors. -/
theorem tendsto_cylinderSectorPartition_log_ratio {N k j : ℕ} (hN : 0 < N)
    (c : ℝ) (hc : 0 ≤ c) [Nonempty (RowSector N k)] [Nonempty (RowSector N j)] :
    Tendsto (fun m : ℕ => Real.log (cylinderSectorPartition c N m k /
      cylinderSectorPartition c N m j) / ((N : ℝ) * ((m : ℝ) + 1))) atTop
      (𝓝 ((Real.log (sectorSpectralRadius N k c) - Real.log (sectorSpectralRadius N j c)) / N)) := by
  have hp {i : ℕ} [Nonempty (RowSector N i)] (m : ℕ) : 0 < cylinderSectorPartition c N m i := by
    have hr : 0 < sectorSpectralRadius N i c :=
      lt_of_lt_of_le (by norm_num) (sectorPartition_bounds hN c hc 0).1
    exact (mul_pos (div_pos (by norm_num) hr) (pow_pos hr m)).trans_le
      (cylinderSectorPartition_bounds hN c hc m).1
  simp_rw [Real.log_div (hp _).ne' (hp _).ne', sub_div]
  exact (tendsto_cylinderSectorPartition_log_density (k := k) hN c hc).sub
    (tendsto_cylinderSectorPartition_log_density (k := j) hN c hc)

end

end SquareIce.Environment.Torus.SixVertexRowTrace
