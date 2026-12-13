import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SquareIce.Analysis.FiniteCell.CellAveraging

/-!
# Spatial covariance summation for the actual square grid

This module works with an arbitrary probability measure, not a finite
uniform probability space. The cells are indexed by Fin N × Fin N.
At fixed checkerboard phase, center every cell by its own mean.
A covariance estimate on the physical law is still required.
The geometric estimate separates nearby pairs from distant pairs;
it avoids summation of a power over concentric boundaries.
-/

open scoped BigOperators
open MeasureTheory
namespace SquareIce.CellAveraging
noncomputable section

/-- The actual neighboring cell indices at grid distance at most d. -/
def nearbyCells {N : ℕ} (k : Fin N × Fin N) (d : ℕ) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun l =>
    k.1.val≤l.1.val+d ∧ l.1.val≤k.1.val+d ∧
    k.2.val≤l.2.val+d ∧ l.2.val≤k.2.val+d)

/-- At most (2d+1)^2 cells are within grid distance d of any cell,
including cells adjacent to the large-square boundary. -/
theorem card_nearbyCells_le {N : ℕ} (k : Fin N × Fin N) (d : ℕ) :
    (nearbyCells k d).card≤(2*d+1)^2 := by
  let e : (Fin N × Fin N) ↪ (ℕ × ℕ) :=
    ⟨fun l => (l.1.val,l.2.val),by
      intro a b h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  let I := Finset.Icc (k.1.val-d) (k.1.val+d)
  let J := Finset.Icc (k.2.val-d) (k.2.val+d)
  have hsub : (nearbyCells k d).map e ⊆ I ×ˢ J := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hx
    simp only [nearbyCells,Finset.mem_filter,Finset.mem_univ,true_and] at hl
    simp only [Finset.mem_product,I,J,Finset.mem_Icc]
    change (k.1.val-d ≤ l.1.val ∧ l.1.val ≤ k.1.val+d) ∧
      (k.2.val-d ≤ l.2.val ∧ l.2.val ≤ k.2.val+d)
    omega
  have hI : I.card≤2*d+1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hJ : J.card≤2*d+1 := by
    dsimp [J]
    rw [Nat.card_Icc]
    omega
  calc
    _ = ((nearbyCells k d).map e).card := by simp
    _ ≤ (I ×ˢ J).card := Finset.card_le_card hsub
    _ = I.card*J.card := Finset.card_product I J
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul hI hJ

/-- Integrate the exact finite square of the cell average. All
pairwise products are on the same probability space. -/
theorem integral_gridAverage_sq_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (X : Fin N × Fin N → Ω → ℝ)
    (hprod : ∀ k l, Integrable (fun ω => X k ω*X l ω) μ) :
    (∫ ω, (((N:ℝ)^2)⁻¹*∑ k : Fin N × Fin N,X k ω)^2 ∂μ) =
      (((N:ℝ)^2)⁻¹)^2*
        ∑ k : Fin N × Fin N,∑ l : Fin N × Fin N,
          ∫ ω, X k ω*X l ω ∂μ := by
  simp only [mul_pow]
  rw [integral_const_mul]
  congr 1
  have he (ω : Ω) :
      (∑ k : Fin N × Fin N,X k ω)^2 =
        ∑ k : Fin N × Fin N,∑ l : Fin N × Fin N,X k ω*X l ω := by
    rw [pow_two,Finset.sum_mul_sum]
  simp only [he]
  rw [integral_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_finsetSum Finset.univ]
    intro l _
    exact hprod k l
  · intro k _
    exact integrable_finsetSum _ (fun l _ => hprod k l)

/-- Near/far covariance summation on the actual N-by-N grid. A
different fixed-phase mean can be subtracted from each X before
applying the result. No conditional independence is assumed. -/
theorem integral_gridAverage_sq_le_of_covariance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (hN : 0<N) (X : Fin N × Fin N → Ω → ℝ)
    (hprod : ∀ k l, Integrable (fun ω => X k ω*X l ω) μ)
    (d : ℕ) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hnear : ∀ k l, l ∈ nearbyCells k d → (∫ ω,X k ω*X l ω ∂μ)≤A)
    (hfar : ∀ k l, l ∉ nearbyCells k d → (∫ ω,X k ω*X l ω ∂μ)≤B) :
    (∫ ω, (((N:ℝ)^2)⁻¹*∑ k : Fin N × Fin N,X k ω)^2 ∂μ)≤
      A*((2*(d:ℝ)+1)/(N:ℝ))^2+B := by
  classical
  let C (k l : Fin N × Fin N) := ∫ ω,X k ω*X l ω ∂μ
  let K := (N:ℝ)^2
  have hK : 0<K := by dsimp [K]; positivity
  have hcard : (Fintype.card (Fin N × Fin N):ℝ)=K := by
    simp [K,Fintype.card_prod,pow_two]
  have hrow (k : Fin N × Fin N) :
      (∑ l : Fin N × Fin N,C k l)≤A*(2*(d:ℝ)+1)^2+B*K := by
    have hpoint (l : Fin N × Fin N) :
        C k l≤(if l ∈ nearbyCells k d then A else 0)+B := by
      by_cases h : l ∈ nearbyCells k d
      · rw [if_pos h]
        exact (hnear k l h).trans (le_add_of_nonneg_right hB)
      · rw [if_neg h,zero_add]
        exact hfar k l h
    have hcount : ((nearbyCells k d).card:ℝ)≤(2*(d:ℝ)+1)^2 := by
      exact_mod_cast card_nearbyCells_le k d
    calc
      _ ≤ ∑ l : Fin N × Fin N,((if l ∈ nearbyCells k d then A else 0)+B) :=
        Finset.sum_le_sum fun l _ => hpoint l
      _ = ((nearbyCells k d).card:ℝ)*A+K*B := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have hf : (Finset.univ.filter (fun l : Fin N × Fin N =>
            l ∈ nearbyCells k d))=nearbyCells k d := by ext l; simp
        rw [hf]
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcard]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcount hA
        linarith only [h]
  rw [integral_gridAverage_sq_eq μ X hprod]
  change (K⁻¹)^2*(∑ k : Fin N × Fin N,∑ l : Fin N × Fin N,C k l)≤_
  have hsum :
      (∑ k : Fin N × Fin N,∑ l : Fin N × Fin N,C k l)≤
        ∑ _k : Fin N × Fin N,(A*(2*(d:ℝ)+1)^2+B*K) :=
    Finset.sum_le_sum fun k _ => hrow k
  calc
    _ ≤ (K⁻¹)^2*(∑ _k : Fin N × Fin N,(A*(2*(d:ℝ)+1)^2+B*K)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
      have hn : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
      dsimp [K]
      field_simp [hn]

/-- A scalar estimate for the choice d approximately sqrt(N*T).
Here T is the old radius measured in units of the side-r cell.
The near contribution has order T/N; the far contribution has
order (T/N)^(p/2), so the exponent is min(1,p/2). -/
theorem near_far_scale_bound {N T d p : ℝ}
    (hN : 1≤N) (hT : 1≤T) (hTN : T≤N) (hp : 0≤p)
    (hd : Real.sqrt (N*T)≤d) (hd' : d≤Real.sqrt (N*T)+1) :
    ((2*d+1)/N)^2+(T/d)^p≤
      26*(T/N)^(min 1 (p/2)) := by
  have hn : 0<N := by linarith
  have ht : 0<T := by linarith
  have hnt : 1≤N*T := by
    calc
      1=1*1 := by ring
      _≤N*T := mul_le_mul hN hT (by norm_num) hn.le
  have hs : 1≤Real.sqrt (N*T) := by
    have h := Real.sqrt_le_sqrt hnt
    simpa using h
  have hd0 : 0<d := by linarith
  have hs2 : (Real.sqrt (N*T))^2=N*T := Real.sq_sqrt (mul_nonneg hn.le ht.le)
  have hnear : ((2*d+1)/N)^2≤25*(T/N) := by
    have h : 2*d+1≤5*Real.sqrt (N*T) := by linarith
    have h0 : 0≤2*d+1 := by positivity
    have hh := (sq_le_sq₀ h0 (by positivity : 0≤5*Real.sqrt (N*T))).mpr h
    rw [mul_pow,hs2] at hh
    have he := mul_le_mul_of_nonneg_right hh (sq_nonneg N⁻¹)
    calc
      _ = (2*d+1)^2*(N⁻¹)^2 := by rw [div_eq_mul_inv,mul_pow]
      _ ≤ 25*(N*T)*(N⁻¹)^2 := by
        norm_num at he
        simpa only [inv_pow] using he
      _ = _ := by field_simp [hn.ne']
  have hfar0 : T/d≤Real.sqrt (T/N) := by
    have h1 : T^2≤(T/N)*d^2 := by
      have hd2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hd0.le).mpr hd
      rw [hs2] at hd2
      have h := mul_le_mul_of_nonneg_left hd2 (div_nonneg ht.le hn.le)
      calc
        _ = T/N*(N*T) := by field_simp [hn.ne']
        _ ≤ _ := h
    apply (sq_le_sq₀ (div_nonneg ht.le hd0.le) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (div_nonneg ht.le hn.le),div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hd0)).mpr h1
  have hfar : (T/d)^p≤(T/N)^(p/2) := by
    calc
      _ ≤ (Real.sqrt (T/N))^p := Real.rpow_le_rpow (div_nonneg ht.le hd0.le) hfar0 hp
      _ = _ := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_mul (div_nonneg ht.le hn.le)]
        congr 1
        ring
  have hu : T/N≤1 := (div_le_iff₀ hn).mpr (by simpa using hTN)
  have hu0 : 0<T/N := div_pos ht hn
  have ha : T/N≤(T/N)^(min 1 (p/2)) := by
    conv_lhs => rw [← Real.rpow_one (T/N)]
    exact Real.rpow_le_rpow_of_exponent_ge hu0 hu (min_le_left _ _)
  have hb : (T/N)^(p/2)≤(T/N)^(min 1 (p/2)) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu (min_le_right _ _)
  linarith only [hnear,hfar,ha,hb]

end
end SquareIce.CellAveraging
