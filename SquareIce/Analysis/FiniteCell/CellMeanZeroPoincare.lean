import SquareIce.Analysis.FiniteCell.CellEnergyResidual

/-!
# Mean-zero Poincare inequality on the weighted rectangular cell

Use the existing natural-number path inequality on a shifted chain.
Successive averaging in the two directions retains the half weights
on sides and the quarter weights at corners. No Dirichlet boundary
condition is imposed on the centred residual potential.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace

noncomputable section

private def probWeight (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  (N : ℝ)⁻¹ * coordWeight N i

private lemma probWeight_nonneg (N : ℕ) (i : Fin (N + 1)) :
    0 ≤ probWeight N i :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (coordWeight_pos i).le

private lemma probWeight_sum {N : ℕ} (hN : 0 < N) :
    (∑ i : Fin (N + 1), probWeight N i) = 1 := by
  unfold probWeight
  rw [← Finset.mul_sum, coordWeight_sum hN,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

private def weightedMean {ι : Type*} [Fintype ι] (w v : ι → ℝ) : ℝ :=
  ∑ i, w i * v i

private lemma weightedCenteredSq_eq {ι : Type*} [Fintype ι]
    (w v : ι → ℝ) (h : ∑ i, w i = 1) (a : ℝ) :
    (∑ i, w i * (v i - a) ^ 2) =
      (∑ i, w i * v i ^ 2) - 2 * a * weightedMean w v + a ^ 2 := by
  have he (i : ι) : w i * (v i - a) ^ 2 =
      w i * v i ^ 2 - (2 * a) * (w i * v i) + a ^ 2 * w i := by ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, h, mul_one] ; rfl

private lemma weightedMean_sq_le {ι : Type*} [Fintype ι]
    (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    weightedMean w v ^ 2 ≤ ∑ i, w i * v i ^ 2 := by
  have h := weightedCenteredSq_eq w v hs (weightedMean w v)
  have hnon : 0 ≤ ∑ i, w i * (v i - weightedMean w v) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  nlinarith only [h, hnon]

private lemma weightedCenteredSq_le_anchor {ι : Type*} [Fintype ι]
    (w v : ι → ℝ) (h : ∑ i, w i = 1) (a : ℝ) :
    (∑ i, w i * v i ^ 2) - weightedMean w v ^ 2 ≤
      ∑ i, w i * (v i - a) ^ 2 := by
  rw [weightedCenteredSq_eq w v h a]
  nlinarith only [sq_nonneg (a - weightedMean w v)]

private lemma fin_chain_left_diff_sq_le {N : ℕ}
    (v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (v i - v 0) ^ 2 ≤ (N : ℝ) * ∑ k : Fin N, (v k.succ - v k.castSucc) ^ 2 := by
  let f : ℕ → ℝ := fun k => if hk : k < N + 1 then v ⟨k,hk⟩ - v 0 else 0
  have h0 : f 0 = 0 := by simp [f]
  have h := FiniteCell.Response.nat_left_dirichlet_sq_le N i.val
    (Nat.le_of_lt_succ i.isLt) f h0
  have hi : f i.val = v i - v 0 := by simp only [f, i.isLt, dite_true]
  rw [hi, ← Fin.sum_univ_eq_sum_range
    (fun k => (f (k + 1) - f k) ^ 2) N] at h
  have he (k : Fin N) : (f (k.val + 1) - f k.val) ^ 2 =
      (v k.succ - v k.castSucc) ^ 2 := by
    have hk : k.val < N + 1 := by omega
    have hk' : k.val + 1 < N + 1 := by omega
    have h1 : f (k.val + 1) = v k.succ - v 0 := by
      simp only [f, hk', dite_true] ; rfl
    have h2 : f k.val = v k.castSucc - v 0 := by
      simp only [f, hk, dite_true] ; rfl
    rw [h1,h2]
    ring
  simpa only [he] using h

/-- Normalized variance bound for a weighted finite chain with arbitrary
endpoint values, derived from the native left-path inequality. -/
private theorem coordWeight_variance_le_chainEnergy {N : ℕ} (hN : 0 < N)
    (v : Fin (N + 1) → ℝ) :
    (∑ i, probWeight N i * v i ^ 2) -
      (weightedMean (probWeight N) v) ^ 2 ≤
      (N : ℝ) * ∑ k : Fin N, (v k.succ - v k.castSucc) ^ 2 := by
  calc
    _ ≤ ∑ i, probWeight N i * (v i - v 0) ^ 2 :=
      weightedCenteredSq_le_anchor (probWeight N) v (probWeight_sum hN) (v 0)
    _ ≤ ∑ i : Fin (N + 1), probWeight N i *
          ((N : ℝ) * ∑ k : Fin N, (v k.succ - v k.castSucc) ^ 2) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (fin_chain_left_diff_sq_le v i)
          (probWeight_nonneg N i)
    _ = _ := by rw [← Finset.sum_mul, probWeight_sum hN, one_mul]

private lemma normalized_vertex_sq (U : Rect) (v : Vertex U → ℝ) :
    vertexInner U v v =
      ∑ j : Fin (U.n + 1), probWeight U.n j *
        ∑ i : Fin (U.m + 1), probWeight U.m i * v (i,j) ^ 2 := by
  unfold vertexInner
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  unfold vertexWeight probWeight area
  rw [mul_inv_rev]
  ring

private lemma normalized_vertex_mean (U : Rect) (v : Vertex U → ℝ) :
    vertexMean U v =
      weightedMean (probWeight U.n)
        (fun j => weightedMean (probWeight U.m) (fun i => v (i,j))) := by
  unfold vertexMean vertexInner weightedMean
  simp only [mul_one]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  unfold vertexWeight probWeight area
  rw [mul_inv_rev]
  ring

/-- Exact rectangular centred Poincare inequality. The two terms use the
actual horizontal and vertical energies with their original weights. -/
theorem vertexInner_sub_mean_sq_le_directionalEnergy (U : Rect)
    (v : Vertex U → ℝ) :
    vertexInner U v v - vertexMean U v ^ 2 ≤
      (area U)⁻¹ * ((U.m : ℝ) ^ 2 * horizontalEnergy U (gradient U v) +
        (U.n : ℝ) ^ 2 * verticalEnergy U (gradient U v)) := by
  let a := probWeight U.m
  let b := probWeight U.n
  let w : Fin (U.n + 1) → ℝ := fun j => weightedMean a (fun i => v (i,j))
  have hrow (j : Fin (U.n + 1)) :
      (∑ i, a i * v (i,j) ^ 2) - w j ^ 2 ≤
        (U.m : ℝ) * ∑ k : Fin U.m, (v (k.succ,j) - v (k.castSucc,j)) ^ 2 :=
    coordWeight_variance_le_chainEnergy U.hm (fun i => v (i,j))
  have hrows := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (U.n + 1)))) =>
    mul_le_mul_of_nonneg_left (hrow j) (probWeight_nonneg U.n j))
  have hrows' :
      (∑ j, b j * ∑ i, a i * v (i,j) ^ 2) -
        (∑ j, b j * w j ^ 2) ≤
        (U.m : ℝ) * (U.n : ℝ)⁻¹ * horizontalEnergy U (gradient U v) := by
    have hr :
        (∑ j, b j * ((U.m : ℝ) * ∑ k : Fin U.m,
          (v (k.succ,j) - v (k.castSucc,j)) ^ 2)) =
        (U.m : ℝ) * (U.n : ℝ)⁻¹ * horizontalEnergy U (gradient U v) := by
      unfold horizontalEnergy
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      simp only [gradient_h]
      dsimp [b, probWeight]
      ring
    rw [hr] at hrows
    simpa only [mul_sub, Finset.sum_sub_distrib] using hrows
  have hcol := coordWeight_variance_le_chainEnergy U.hn w
  have hdifference (k : Fin U.n) :
      w k.succ - w k.castSucc =
        weightedMean a (fun i => v (i,k.succ) - v (i,k.castSucc)) := by
    unfold w weightedMean
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hdiff (k : Fin U.n) :
      (w k.succ - w k.castSucc) ^ 2 ≤
        ∑ i, a i * (v (i,k.succ) - v (i,k.castSucc)) ^ 2 := by
    rw [hdifference]
    exact weightedMean_sq_le a _ (probWeight_nonneg U.m) (probWeight_sum U.hm)
  have hcols' :
      (∑ j, b j * w j ^ 2) - (weightedMean b w) ^ 2 ≤
        (U.n : ℝ) * (U.m : ℝ)⁻¹ * verticalEnergy U (gradient U v) := by
    calc
      _ ≤ (U.n : ℝ) * ∑ k : Fin U.n, (w k.succ - w k.castSucc) ^ 2 := hcol
      _ ≤ (U.n : ℝ) * ∑ k : Fin U.n,
          ∑ i : Fin (U.m + 1), a i * (v (i,k.succ) - v (i,k.castSucc)) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hdiff k)
          (Nat.cast_nonneg _)
      _ = _ := by
        unfold verticalEnergy
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        simp only [gradient_v]
        dsimp [a, probWeight]
        ring
  rw [normalized_vertex_sq, normalized_vertex_mean]
  change (∑ j, b j * ∑ i, a i * v (i,j) ^ 2) -
    (weightedMean b w) ^ 2 ≤ _
  have h := add_le_add hrows' hcols'
  have hm : (U.m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr U.hm.ne'
  have hn : (U.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr U.hn.ne'
  have he : (U.m : ℝ) * (U.n : ℝ)⁻¹ * horizontalEnergy U (gradient U v) +
      (U.n : ℝ) * (U.m : ℝ)⁻¹ * verticalEnergy U (gradient U v) =
      (area U)⁻¹ * ((U.m : ℝ) ^ 2 * horizontalEnergy U (gradient U v) +
        (U.n : ℝ) ^ 2 * verticalEnergy U (gradient U v)) := by
    unfold area
    field_simp [hm,hn]
  rw [← he]
  linarith only [h]

/-- The exact mean-zero Poincare inequality required for the centred
residual in eq:local.cell.moments, on any square of positive side. -/
theorem vertexInner_meanZero_le_squareEnergy (U : Rect) (hU : U.m = U.n)
    (v : Vertex U → ℝ) (hv : vertexMean U v = 0) :
    vertexInner U v v ≤ (U.m : ℝ) ^ 2 * ‖gradient U v‖ ^ 2 := by
  have h := vertexInner_sub_mean_sq_le_directionalEnergy U v
  rw [hv, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at h
  rw [norm_sq_eq_unnormalizedEnergy, unnormalizedEnergy_eq]
  have hcast : (U.n : ℝ) = (U.m : ℝ) := by exact_mod_cast hU.symm
  rw [hcast] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring


/-- The forward index on a finite interval, with zero difference at the
last index. This permits an edge component to be treated as a chain
without adding an artificial derivative at its endpoint. -/
def nextOrLast {N : ℕ} (i : Fin N) : Fin N :=
  if h : i.val+1<N then ⟨i.val+1,h⟩ else i

private theorem uniform_chain_anchor {N : ℕ} (hN : 0<N)
    (v : Fin N → ℝ) (i : Fin N) :
    (v i-v ⟨0,hN⟩)^2 ≤
      (N:ℝ)*∑ k : Fin N,(v (nextOrLast k)-v k)^2 := by
  let last : Fin N := ⟨N-1,by omega⟩
  let f : ℕ → ℝ := fun k =>
    (if h:k<N then v ⟨k,h⟩ else v last)-v ⟨0,hN⟩
  have h0 : f 0=0 := by simp [f,hN]
  have h := FiniteCell.Response.nat_left_dirichlet_sq_le N i.val
    (Nat.le_of_lt i.isLt) f h0
  have hi : f i.val=v i-v ⟨0,hN⟩ := by simp [f,i.isLt]
  rw [hi,← Fin.sum_univ_eq_sum_range (fun k => (f (k+1)-f k)^2) N] at h
  have he (k : Fin N) : (f (k.val+1)-f k.val)^2 =
      (v (nextOrLast k)-v k)^2 := by
    by_cases hk : k.val+1<N
    · simp only [f,k.isLt,dite_true,hk,nextOrLast]
      ring
    · have hl : last=k := by
        apply Fin.ext
        change N-1=k.val
        have hlt := k.isLt
        omega
      simp [f,k.isLt,hk,nextOrLast,hl]
  simpa only [he] using h

private theorem uniform_chain_variance {N : ℕ} (hN : 0<N)
    (v : Fin N → ℝ) :
    (∑ i : Fin N,(N:ℝ)⁻¹*v i^2)-
      (weightedMean (fun _ : Fin N => (N:ℝ)⁻¹) v)^2 ≤
      (N:ℝ)*∑ k : Fin N,(v (nextOrLast k)-v k)^2 := by
  let a : Fin N → ℝ := fun _ => (N:ℝ)⁻¹
  have ha : ∑ i : Fin N,a i=1 := by
    simp only [a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  calc
    _ ≤ ∑ i : Fin N,a i*(v i-v ⟨0,hN⟩)^2 :=
      weightedCenteredSq_le_anchor a v ha _
    _ ≤ ∑ i : Fin N,a i*((N:ℝ)*∑ k : Fin N,(v (nextOrLast k)-v k)^2) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (uniform_chain_anchor hN v i)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by rw [← Finset.sum_mul,ha,one_mul]

/-- Poincare inequality for one edge component on a square of side r.
The longitudinal index has r equally weighted values, the transverse
index has r+1 trapezoidally weighted values. This is exactly the edge
component in the manuscript, rather than a vertex field with modified
endpoint weights. -/
theorem square_edge_array_variance_le {r : ℕ} (hr : 0<r)
    (v : Fin r → Fin (r+1) → ℝ) :
    let m := ((r:ℝ)⁻¹)^2*∑ j : Fin (r+1),coordWeight r j*∑ i : Fin r,v i j
    ((r:ℝ)⁻¹)^2*∑ j : Fin (r+1),coordWeight r j*
      ∑ i : Fin r,(v i j-m)^2 ≤
      (∑ j : Fin (r+1),coordWeight r j*
        ∑ i : Fin r,(v (nextOrLast i) j-v i j)^2)+
      ∑ i : Fin r,∑ j : Fin r,(v i j.succ-v i j.castSucc)^2 := by
  dsimp only
  let a : Fin r → ℝ := fun _ => (r:ℝ)⁻¹
  let b := probWeight r
  let w : Fin (r+1) → ℝ := fun j => weightedMean a (fun i => v i j)
  let m := ((r:ℝ)⁻¹)^2*∑ j : Fin (r+1),coordWeight r j*∑ i : Fin r,v i j
  have hr0 : (r:ℝ)≠0 := Nat.cast_ne_zero.mpr hr.ne'
  have ha : (∑ i : Fin r,a i)=1 := by
    simp only [a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ hr0
  have hb : ∑ j : Fin (r+1),b j=1 := probWeight_sum hr
  have ha0 (i : Fin r) : 0≤a i := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hrow (j : Fin (r+1)) :
      (∑ i : Fin r,a i*(v i j)^2)-w j^2 ≤
      (r:ℝ)*∑ i : Fin r,(v (nextOrLast i) j-v i j)^2 :=
    uniform_chain_variance hr (fun i => v i j)
  have hrows :
      (∑ j : Fin (r+1),b j*∑ i : Fin r,a i*(v i j)^2)-
        ∑ j : Fin (r+1),b j*w j^2 ≤
        ∑ j : Fin (r+1),coordWeight r j*∑ i : Fin r,(v (nextOrLast i) j-v i j)^2 := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (r+1)))) =>
      mul_le_mul_of_nonneg_left (hrow j) (probWeight_nonneg r j))
    have he (j : Fin (r+1)) :
        b j*((r:ℝ)*∑ i : Fin r,(v (nextOrLast i) j-v i j)^2) =
        coordWeight r j*∑ i : Fin r,(v (nextOrLast i) j-v i j)^2 := by
      dsimp [b,probWeight]
      field_simp [hr0]
    calc
      (∑ j : Fin (r+1), b j * ∑ i : Fin r, a i * (v i j) ^ 2) -
          ∑ j : Fin (r+1), b j * w j ^ 2 ≤
          ∑ j : Fin (r+1), b j *
            ((r : ℝ) * ∑ i : Fin r, (v (nextOrLast i) j - v i j) ^ 2) := by
        simpa only [mul_sub, Finset.sum_sub_distrib] using h
      _ = ∑ j : Fin (r+1), coordWeight r j *
          ∑ i : Fin r, (v (nextOrLast i) j - v i j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        exact he j
  have hcol := coordWeight_variance_le_chainEnergy hr w
  have hd (j : Fin r) :
      w j.succ-w j.castSucc=weightedMean a (fun i => v i j.succ-v i j.castSucc) := by
    unfold w weightedMean
    simp only [mul_sub,Finset.sum_sub_distrib]
  have hdiff (j : Fin r) :
      (w j.succ-w j.castSucc)^2 ≤
        ∑ i : Fin r,a i*(v i j.succ-v i j.castSucc)^2 := by
    rw [hd]
    exact weightedMean_sq_le a _ ha0 ha
  have hcols :
      (∑ j : Fin (r+1),b j*w j^2)-(weightedMean b w)^2 ≤
      ∑ i : Fin r,∑ j : Fin r,(v i j.succ-v i j.castSucc)^2 := by
    calc
      _ ≤ (r:ℝ)*∑ j : Fin r,(w j.succ-w j.castSucc)^2 := hcol
      _ ≤ (r:ℝ)*∑ j : Fin r,∑ i : Fin r,a i*(v i j.succ-v i j.castSucc)^2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hdiff j) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [a]
        field_simp [hr0]
  have hnormalize (g : Fin r → Fin (r+1) → ℝ) :
      (∑ j : Fin (r+1),b j*∑ i : Fin r,a i*g i j)=
        ((r:ℝ)⁻¹)^2*∑ j : Fin (r+1),coordWeight r j*∑ i : Fin r,g i j := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a,b,probWeight]
    ring
  have hm : weightedMean b w=m := by
    unfold weightedMean w
    exact hnormalize v
  have hcent :
      (∑ j : Fin (r+1),b j*∑ i : Fin r,a i*(v i j-m)^2)=
        (∑ j : Fin (r+1),b j*∑ i : Fin r,a i*(v i j)^2)-m^2 := by
    have he (j : Fin (r+1)) :
        (∑ i : Fin r,a i*(v i j-m)^2)=
          (∑ i : Fin r,a i*(v i j)^2)-2*m*w j+m^2 :=
      weightedCenteredSq_eq a (fun i => v i j) ha m
    simp_rw [he,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin (r+1),b j*(2*m*w j))=2*m*m := by
      calc
        _ = 2*m*weightedMean b w := by
          unfold weightedMean
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [hm]
    have h2 : (∑ j : Fin (r+1),b j*m^2)=m^2 := by rw [← Finset.sum_mul,hb,one_mul]
    rw [h1,h2]
    ring
  rw [hm] at hcols
  have h := add_le_add hrows hcols
  rw [hnormalize] at hcent
  change ((r:ℝ)⁻¹)^2*∑ j : Fin (r+1),coordWeight r j*
    ∑ i : Fin r,(v i j-m)^2 ≤ _
  rw [hcent]
  linarith only [h]

end

end SquareIce.CellGrid.Rect
