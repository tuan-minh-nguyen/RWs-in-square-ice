import SquareIce.Analysis.O3CellNeumann
import SquareIce.Analysis.O3HarmonicMean
import SquareIce.Analysis.CellResponse

/-!
# Deterministic estimates in the fixed-cutoff contraction

The improved Poincare estimate is reduced to the two actual edge-space
bounds for the cellwise mean projection. The geometric partition
construction and oscillation estimate are deliberately explicit premises.
The final scalar absorption retains a contraction factor strictly below
one and the entire error term.
-/

namespace SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

private lemma vertexInner_centering (U : Rect) (w : Vertex U → ℝ) :
    vertexMean U (fun x => w x-vertexMean U w)=0 := by
  have he : (fun x => w x-vertexMean U w) =
      w-(fun _ => vertexMean U w) := rfl
  rw [he]
  change cellMeanMap U (w-(fun _ => vertexMean U w))=0
  rw [map_sub]
  change vertexMean U w-vertexMean U (fun _ => vertexMean U w)=0
  rw [vertexMean_const,sub_self]

private lemma gradient_centering (U : Rect) (w : Vertex U → ℝ) :
    gradient U (fun x => w x-vertexMean U w)=gradient U w := by
  funext e
  cases e <;> simp only [gradient_h,gradient_v] <;> ring

/-- Improved centred Poincare inequality from the two projected
gradient bounds. P must be the actual cellwise mean projection for the
manuscript application; this lemma does not construct the partition. -/
theorem improvedPoincare_of_projection (U : Rect) (hU : U.m=U.n)
    (w : Vertex U → ℝ) (P : EdgeField U →ₗ[ℝ] EdgeField U)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (horth : ∀ F G : EdgeField U,
      inner ℝ F G=inner ℝ (P F) (P G)+
        inner ℝ (F-P F) (G-P G))
    (hcontract : ∀ F : EdgeField U, ‖P F‖≤‖F‖ ∧ ‖F-P F‖≤‖F‖)
    (hmean : ‖P (gradient U w)‖≤a*‖gradient U w‖)
    (hosc : ∀ φ : Vertex U → ℝ,
      vertexMean U φ=0 →
      cellNeumann U φ=(fun x => w x-vertexMean U w) →
      ‖gradient U φ-P (gradient U φ)‖≤
        b*Real.sqrt (vertexInner U (fun x => w x-vertexMean U w)
          (fun x => w x-vertexMean U w))) :
    Real.sqrt (vertexInner U (fun x => w x-vertexMean U w)
      (fun x => w x-vertexMean U w)) ≤
      (a*(U.m:ℝ)+b)*‖gradient U w‖ := by
  let f : Vertex U → ℝ := fun x => w x-vertexMean U w
  have hf : vertexMean U f=0 := vertexInner_centering U w
  obtain ⟨φ,⟨hφ,hsolve⟩,_⟩ := existsUnique_cellNeumann U hU f hf
  let v := Real.sqrt (vertexInner U f f)
  have hv0 : 0≤v := Real.sqrt_nonneg _
  have hv : v^2=vertexInner U f f :=
    Real.sq_sqrt (weighted_vertex_self_nonneg U f)
  have hφsq := cellNeumann_gradient_sq_le U hU f φ hφ hsolve
  have hφnorm : ‖gradient U φ‖≤(U.m:ℝ)*v := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hv0)).mp
    rw [mul_pow,hv]
    exact hφsq
  have hpair := cellNeumann_pairing U f φ
  rw [hsolve] at hpair
  have hg : gradient U f=gradient U w := gradient_centering U w
  rw [hg,horth] at hpair
  have h1 : inner ℝ (P (gradient U w)) (P (gradient U φ)) ≤
      a*‖gradient U w‖*((U.m:ℝ)*v) :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hmean ((hcontract _).1.trans hφnorm)
        (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))))
  have h2 : inner ℝ (gradient U w-P (gradient U w))
      (gradient U φ-P (gradient U φ)) ≤
      ‖gradient U w‖*(b*v) :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hcontract _).2 (hosc φ hφ hsolve) (norm_nonneg _) (norm_nonneg _)))
  have he : v^2≤v*((a*(U.m:ℝ)+b)*‖gradient U w‖) := by
    rw [hv,hpair]
    calc
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  change v≤_
  by_cases hz : v=0
  · rw [hz]
    positivity
  · apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hv0 (Ne.symm hz))
    nlinarith only [he]

end
end SquareIce.CellGrid.Rect

namespace SquareIce.FiniteCell.Grid
open scoped BigOperators InnerProductSpace
open SquareIce.CellGrid SquareIce.CellGrid.Rect
noncomputable section

/-- The local flux comparison used in celfm before expectation.
The matrix error is measured on the actual normalized datum. -/
theorem adjointHarmonic_flux_comparison (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) {s C₀ : ℝ} (hs : 0<s) (hC₀ : 0≤C₀)
    (hA : ∀ P : Datum2, inner ℝ P (coarseOperator ν hν
      (streamOperator U g) (datumConstant U) (potZero U) (solZero U) P) ≤
      C₀*(s*‖WithLp.fst P‖^2+s⁻¹*‖WithLp.snd P‖^2))
    (w z : EdgeField U)
    (hw : w ∈ adjointHarmonic ν (streamOperator U g) (pot U) (potZero U))
    (hz : z ∈ adjointHarmonic ν (streamOperator U g) (pot U) (potZero U)) :
    s⁻¹*‖datumMean U (-adjointFlux ν (streamOperator U g) w)‖^2 ≤
      4*C₀*ν*‖w-z‖^2+
      2*s⁻¹*‖datumMean U (-adjointFlux ν (streamOperator U g) z)‖^2 := by
  let K := streamOperator U g
  let J : EdgeField U → EuclideanSpace ℝ (Fin 2) :=
    fun v => datumMean U (-adjointFlux ν K v)
  have hsub : w-z ∈ adjointHarmonic ν K (pot U) (potZero U) :=
    (adjointHarmonic ν K (pot U) (potZero U)).sub_mem hw hz
  have h := adjointHarmonic_mean_bound U g ν hν hs hC₀ hA (w-z) hsub
  change s*‖datumMean U (w-z)‖^2+s⁻¹*‖J (w-z)‖^2≤_ at h
  have hsmall : s⁻¹*‖J (w-z)‖^2≤2*C₀*ν*‖w-z‖^2 :=
    le_trans (le_add_of_nonneg_left (mul_nonneg hs.le (sq_nonneg _))) h
  have he : J w=J (w-z)+J z := by
    dsimp only [J,adjointFlux]
    simp only [smul_sub,map_sub,map_neg,map_add,map_smul]
    module
  have htri : ‖J w‖^2≤2*(‖J (w-z)‖^2+‖J z‖^2) := by
    rw [he]
    have hh := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_add_le (J (w-z)) (J z))
    nlinarith only [hh,sq_nonneg (‖J (w-z)‖-‖J z‖)]
  have hh := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hs.le)
  change s⁻¹*‖J w‖^2≤_
  linarith only [hh,hsmall]

end
end SquareIce.FiniteCell.Grid

namespace SquareIce.O3Contraction
noncomputable section

/-- Final Young inequality and absorption in celdec. The quantities g,
g0, e and E are the final energy, starting energy, squared matrix error
and remaining nonnegative error, respectively. -/
theorem scalar_contraction {g g0 e E A B : ℝ}
    (hg : 0≤g) (hgg : g≤g0) (he : 0≤e) (hE : 0≤E)
    (hA : 0≤A) (hB : 0≤B)
    (h : g≤A*Real.sqrt g*Real.sqrt (g0-g+e)+B*(g0-g)+E) :
    let C := B+A^2/2
    g≤(C/(C+1/2))*g0+(A^2/2*e+E)/(C+1/2) := by
  have _hE : 0≤E := hE
  have _hA : 0≤A := hA
  dsimp only
  let C := B+A^2/2
  have hC : 0≤C := by dsimp [C]; positivity
  have hd : 0<C+1/2 := by linarith
  have hs := sq_nonneg (Real.sqrt g-A*Real.sqrt (g0-g+e))
  have hge : 0≤g0-g+e := by linarith
  have hy : A*Real.sqrt g*Real.sqrt (g0-g+e)≤g/2+A^2*(g0-g+e)/2 := by
    have h1 := Real.sq_sqrt hg
    have h2 := Real.sq_sqrt hge
    calc
      _ ≤ ((Real.sqrt g)^2+(A*Real.sqrt (g0-g+e))^2)/2 := by nlinarith only [hs]
      _ = _ := by
        rw [mul_pow,h1,h2]
        ring
  have hlin : (C+1/2)*g≤C*g0+(A^2/2*e+E) := by
    dsimp only [C]
    nlinarith only [h,hy]
  change g≤_
  rw [div_mul_eq_mul_div,← add_div]
  apply (le_div_iff₀ hd).mpr
  simpa only [mul_comm] using hlin

theorem scalar_contraction_factor {A B : ℝ} (hB : 0≤B) :
    0≤(B+A^2/2)/(B+A^2/2+1/2) ∧
      (B+A^2/2)/(B+A^2/2+1/2)<1 := by
  have hC : 0≤B+A^2/2 := by positivity
  have hd : 0<B+A^2/2+1/2 := by linarith
  exact ⟨div_nonneg hC hd.le,(div_lt_iff₀ hd).mpr (by linarith)⟩

end
end SquareIce.O3Contraction
