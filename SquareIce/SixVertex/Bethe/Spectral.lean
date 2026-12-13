import SquareIce.SixVertex.Bethe.Perron
import SquareIce.SixVertex.Bethe.TransferBridge

set_option autoImplicit false
set_option warningAsError true

/-!
# Identification of the square-ice Bethe eigenvalue

We transport the positive Bethe eigenvector to the existing interlacing
transfer matrix. We prove that its eigenvalue equals the largest absolute
eigenvalue of the sector block. The root equations, vector construction,
positivity, matrix transport and spectral comparison are all proved.
The only sector restrictions are positive width, even particle count and
filling at most one half.
-/

open Real Set Matrix Finset
open ASM.Paper.Ice ASM.Paper.Perron
open SquareIce.Environment.Torus.SixVertexRowTrace
open scoped BigOperators Matrix Classical

namespace SquareIce.SixVertexBethe
noncomputable section

def iceRowSectorEquiv (N n : ℕ) : Sector N n ≃ RowSector N n where
  toFun s := ⟨bitState N s.val,s.property⟩
  invFun s := ⟨(bitState N).symm s.val,by simp [s.property]⟩
  left_inv s := by apply Subtype.ext; simp
  right_inv s := by apply Subtype.ext; simp

theorem sectorMatrix_one_eq (N n : ℕ) (s t : Sector N n) :
    sectorMatrix 1 1 N n s t = sectorTransferMatrix N n 1
      (iceRowSectorEquiv N n s) (iceRowSectorEquiv N n t) :=
  cyclicWeight_one_eq_transferMatrix N s.val t.val

theorem iceBetheRoots_sector_positive {N n : ℕ} (hN : 0<N) (hnN : 2*n≤N)
    (heven : Even n) {x : Fin n → ℝ} (hx : IceBetheRoots N n x) :
    Positive (sectorTransferMatrix N n 1) (iceBetheEigenvalue x) := by
  obtain ⟨v,hv,he⟩ := iceBetheRoots_positive hN hnN heven hx
  let e := iceRowSectorEquiv N n
  refine ⟨fun i => v (e.symm i),fun i => hv _,funext fun j => ?_⟩
  change (∑ i, v (e.symm i)*sectorTransferMatrix N n 1 i j)=_
  rw [←e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  have hmat (i : Sector N n) : sectorTransferMatrix N n 1 (e i) j =
      sectorMatrix 1 1 N n i (e.symm j) := by
    have hh := (sectorMatrix_one_eq N n i (e.symm j)).symm
    change sectorTransferMatrix N n 1 (e i) (e (e.symm j)) = _ at hh
    simpa only [Equiv.apply_symm_apply] using hh
  simp_rw [hmat]
  exact congrFun he (e.symm j)

private theorem positive_eigenvalue_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (ha : ∀ i j, 0≤A i j) {r : ℝ} (hr : Positive A r)
    {l : ℝ} {w : ι → ℝ} (hw : w≠0) (he : Equation A l w) : |l| ≤ r := by
  obtain ⟨v,hv,hve⟩ := hr
  obtain ⟨j,hj⟩ : ∃ j,w j≠0 := Function.ne_iff.mp hw
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i => |w i|/v i) Finset.univ_nonempty
  let c := |w k|/v k
  have hc : 0<c := lt_of_lt_of_le (div_pos (abs_pos.mpr hj) (hv j)) (hk j (mem_univ j))
  have hck : c*v k=|w k| := div_mul_cancel₀ _ (hv k).ne'
  have hwk : 0 < |w k| := hck ▸ mul_pos hc (hv k)
  have hbound (i : ι) : |w i| ≤ c*v i := (div_le_iff₀ (hv i)).mp (hk i (mem_univ i))
  have hh := congrFun he k
  change (∑ i,w i*A i k)=l*w k at hh
  have hhv := congrFun hve k
  change (∑ i,v i*A i k)=r*v k at hhv
  have hh' : |l| * |w k| ≤ r* |w k| := calc
    _ = |∑ i,w i*A i k| := by rw [hh,abs_mul]
    _ ≤ ∑ i,|w i*A i k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i,|w i| * A i k := by simp only [abs_mul,abs_of_nonneg (ha _ _)]
    _ ≤ ∑ i,(c*v i)*A i k := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hbound i) (ha i k)
    _ = r* |w k| := by rw [show (∑ i,c*v i*A i k)=c*(∑ i,v i*A i k) by
        simp only [mul_assoc,Finset.mul_sum],hhv,←mul_assoc,mul_right_comm,hck,mul_comm]
  exact le_of_mul_le_mul_right hh' hwk

private theorem positive_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {r : ℝ} (hr : Positive A r) : r∈spectrum ℝ A := by
  obtain ⟨v,hv,he⟩ := hr
  have hn : v≠0 := fun h => (hv (Classical.arbitrary ι)).ne' (congrFun h _)
  have hd : (r • (1 : Matrix ι ι ℝ)-A).det=0 := Matrix.exists_vecMul_eq_zero_iff.mp
    ⟨v,hn,by rw [Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_one,he,sub_self]⟩
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,Matrix.isUnit_iff_isUnit_det,hd]
  simp

theorem iceBetheRoots_spectralRadius {N n : ℕ} (hN : 0<N) (hnN : 2*n≤N)
    (heven : Even n) {x : Fin n → ℝ} (hx : IceBetheRoots N n x)
    [Nonempty (RowSector N n)] : sectorSpectralRadius N n 1 = iceBetheEigenvalue x := by
  let A := sectorTransferMatrix N n 1
  let hA := sectorTransferMatrix_isHermitian N n 1
  have hp := iceBetheRoots_sector_positive hN hnN heven hx
  have hpos (i j : RowSector N n) : 0≤A i j := transferMatrix_nonneg (by norm_num) _ _
  have hbound (i : RowSector N n) : |hA.eigenvalues i| ≤ iceBetheEigenvalue x := by
    let w : RowSector N n → ℝ := hA.eigenvectorBasis i
    have hn : w≠0 := by
      intro h
      have hb := hA.eigenvectorBasis.orthonormal.1 i
      have h' : hA.eigenvectorBasis i=0 := by ext k; exact congrFun h k
      rw [h',norm_zero] at hb
      norm_num at hb
    have he : Equation A (hA.eigenvalues i) w := by
      rw [Equation,←Matrix.mulVec_transpose,(Matrix.isHermitian_iff_isSymm.mp hA)]
      exact hA.mulVec_eigenvectorBasis i
    exact positive_eigenvalue_bound hpos hp hn he
  have hm := positive_mem_spectrum hp
  rw [hA.spectrum_eq_image_range] at hm
  simp only [RCLike.ofReal_real_eq_id,Set.image_id] at hm
  obtain ⟨i,hi⟩ := hm
  apply le_antisymm
  · unfold sectorSpectralRadius
    exact (Finset.sup'_le_iff _ _).mpr (fun j _ => hbound j)
  · rw [←hi]
    exact (le_abs_self _).trans (Finset.le_sup' (fun j => |hA.eigenvalues j|) (mem_univ i))

theorem iceBetheEigenvalue_ge_two {N n : ℕ} (hN : 0<N) (hnN : 2*n≤N)
    (heven : Even n) {x : Fin n → ℝ} (hx : IceBetheRoots N n x) :
    2 ≤ iceBetheEigenvalue x := by
  let : Nonempty (RowSector N n) := rowSector_nonempty (by omega)
  obtain ⟨v,hv,he⟩ := iceBetheRoots_sector_positive hN hnN heven hx
  let i : RowSector N n := Classical.arbitrary _
  have h := Finset.single_le_sum (f := fun j => v j * sectorTransferMatrix N n 1 j i)
    (fun j _ => mul_nonneg (hv j).le (transferMatrix_nonneg (by norm_num) _ _)) (mem_univ i)
  have hh := congrFun he i
  change (∑ j, v j * sectorTransferMatrix N n 1 j i) = iceBetheEigenvalue x * v i at hh
  rw [hh] at h
  have hdiag : sectorTransferMatrix N n 1 i i = 2 := transferMatrix_apply_self 1 i.val
  rw [hdiag] at h
  nlinarith [hv i]

theorem exists_iceBetheRoots_spectralRadius {N n : ℕ} (hN : 0<N) (hnN : 2*n≤N)
    (heven : Even n) :
    letI : Nonempty (RowSector N n) := rowSector_nonempty (by omega)
    ∃ x : Fin n → ℝ, IceBetheRoots N n x ∧
      sectorSpectralRadius N n 1 = iceBetheEigenvalue x := by
  let : Nonempty (RowSector N n) := rowSector_nonempty (by omega)
  obtain ⟨x,hx⟩ := exists_iceBetheRoots hN hnN
  exact ⟨x,hx,iceBetheRoots_spectralRadius hN hnN heven hx⟩

end
end SquareIce.SixVertexBethe
