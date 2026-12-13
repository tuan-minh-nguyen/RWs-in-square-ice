import SquareIce.InfiniteVolume.NativeO3MaximumMoments
import SquareIce.Analysis.JoinedCell.CanonicalResidual

/-!
# Potential maximum moments on the actual cell law

Use the canonical centred residual and the squared joined maximum estimate.
The entire local observable is a function of the finite face map, so no
measurable selection on a varying probability space is necessary.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3PotentialMoments

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

open SquareIce.InfiniteVolume.NativeO3MaximumMoments

noncomputable section

local instance o3NeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance o3NeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance o3OffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance o3VertexNonempty (U : Rect) : Nonempty (Vertex U) :=
  ⟨(0,0)⟩

/-- Maximum of the sum of the squares of the two actual potentials. -/
def cellPotentialMaxSq (U : Rect) (g : Face U → ℝ) (P : Datum2) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : Vertex U =>
    canonicalCellResidual U g P x ^ 2 + (localPotential U 1 one_pos g P).1 x ^ 2)

theorem cellPotentialMaxSq_nonneg (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    0 ≤ cellPotentialMaxSq U g P := by
  unfold cellPotentialMaxSq
  exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans
    (Finset.le_sup' (fun x : Vertex U =>
      canonicalCellResidual U g P x ^ 2 + (localPotential U 1 one_pos g P).1 x ^ 2)
      (Finset.mem_univ ((0,0) : Vertex U)))

theorem cellPotential_pointwise_sq_le_max (U : Rect) (g : Face U → ℝ)
    (P : Datum2) (x : Vertex U) :
    canonicalCellResidual U g P x ^ 2 + (localPotential U 1 one_pos g P).1 x ^ 2 ≤
      cellPotentialMaxSq U g P := by
  unfold cellPotentialMaxSq
  exact Finset.le_sup' (fun x : Vertex U =>
    canonicalCellResidual U g P x ^ 2 + (localPotential U 1 one_pos g P).1 x ^ 2)
    (Finset.mem_univ x)

private lemma datum_component_abs_le_norm (v : EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) : |v.ofLp j| ≤ ‖v‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  fin_cases j
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- The finite maximum bound retains its r² factor and uses only energy,
the square of the height maximum, and the squared flux datum bound. -/
theorem cellPotentialMaxSq_le (U : Rect) (hU : U.m = U.n)
    (g : Face U → ℝ) (P : Datum2) {s : ℝ} (hs : 1 ≤ s)
    (hp : ‖WithLp.fst P‖ ≤ 2) (hq : ‖WithLp.snd P‖ ≤ 2*s)
    (hgrad : ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val+1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val+1 = w.1.val) → |g w-g z| ≤ 1) :
    cellPotentialMaxSq U g P ≤
      (2:ℝ)^22 * (U.m:ℝ)^2 * (localCellEnergy U g P + s^2 + cellFaceMaxSq U g) := by
  let H := Real.sqrt (cellFaceMaxSq U g)
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hH2 : H^2 = cellFaceMaxSq U g := Real.sq_sqrt (cellFaceMaxSq_nonneg U g)
  have hg (z : Face U) : |g z| ≤ H := by
    apply (sq_le_sq₀ (abs_nonneg _) hH).mp
    rw [sq_abs,hH2]
    exact Finset.le_sup' (fun z : Face U => g z^2) (Finset.mem_univ z)
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hsrc : (2*s+2*H*2)^2 ≤ 32*(s^2+H^2) := by
    linarith only [sq_nonneg (2*s-4*H), sq_nonneg s]
  have hE := localCellEnergy_nonneg U g P
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun x : Vertex U =>
      canonicalCellResidual U g P x ^ 2 + (localPotential U 1 one_pos g P).1 x ^ 2)
  unfold cellPotentialMaxSq
  rw [hx]
  have h := canonicalCellResidual_pointwise_sq_le U hU g P hgrad
    hH (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ 2*s) hg
    (fun j => (datum_component_abs_le_norm (WithLp.fst P) j).trans hp)
    (fun j => (datum_component_abs_le_norm (WithLp.snd P) j).trans hq) x
  calc
    _ ≤ (2:ℝ)^17*(U.m:ℝ)^2*(localCellEnergy U g P + (2*s+2*H*2)^2) := h
    _ ≤ (2:ℝ)^17*(U.m:ℝ)^2*(32*(localCellEnergy U g P+s^2+H^2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsrc,hE]) (by positivity)
    _ = _ := by rw [hH2]; ring

private lemma add_three_pow_four_le {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a+b+c)^4 ≤ 64*(a^4+b^4+c^4) := by
  have h1 := add_pow_le (add_nonneg ha hb) hc 4
  have h2 := add_pow_le ha hb 4
  norm_num at h1 h2
  linarith only [h1,h2,pow_nonneg hc 4]

/-- The eighth maximum moment of both actual potentials. The same canonical
residual occurs in the density identities; the moment constant is uniform
over changing square cells satisfying the stated cutoff conditions. -/
theorem exists_nativeCellPotentialMaxSq_four_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      U.m = U.n → (Fintype.card (Face U) : ℝ) ≤ 4^N →
      1 ≤ s → (N+1 : ℝ) ≤ L*s^2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2*s →
      (∫ a, cellPotentialMaxSq U (augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
        U a 0) P ^ 4 ∂(law D).prod (offsetLaw U)) ≤ C*(U.m:ℝ)^8*s^24 := by
  obtain ⟨CE,hCE,henergy⟩ :=
    exists_nativeLocalEnergy_even_bound_of_scale D E hradius hcross S 3 L hL
  obtain ⟨CH,hCH,hheight⟩ := exists_nativeCellFaceMaxSq_pow_bound D E hradius hcross S 4
  let K : ℝ := (2:ℝ)^88*64
  have hK : 0 < K := by dsimp [K]; norm_num
  refine ⟨K*(CE+1+CH*L^12),by positivity,?_⟩
  intro N U P s hU hcard hs hN hp hq
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let μ := (law D).prod (offsetLaw U)
  let f : (Face U → ℝ) → ℝ := fun g => cellPotentialMaxSq U g P ^ 4
  let e : (Face U → ℝ) → ℝ := fun g => localCellEnergy U g P ^ 4
  let h : (Face U → ℝ) → ℝ := fun g => cellFaceMaxSq U g ^ 4
  let B : ℝ := K*(U.m:ℝ)^8
  have hB : 0 ≤ B := by
    change 0 ≤ K * (U.m : ℝ)^8
    exact mul_nonneg hK.le (by positivity)
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hgood := ae_nativeCellFace_adjacent_abs_le_one D hfinite N U
  have hjoint : ∀ᵐ a ∂μ, ∀ θ : GridOffset U, ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val+1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val+1 = w.1.val) →
      |augmentedCellFaceData G U (a.1,θ) 0 w -
        augmentedCellFaceData G U (a.1,θ) 0 z| ≤ 1 :=
    Measure.quasiMeasurePreserving_fst.ae hgood
  have hpoint : ∀ᵐ a ∂μ, f (A.toFun a) ≤
      B*(e (A.toFun a)+s^8+h (A.toFun a)) := by
    filter_upwards [hjoint] with a ha
    let g := A.toFun a
    have hg := cellPotentialMaxSq_le U hU g P hs hp hq (ha a.2)
    have hp4 := pow_le_pow_left₀ (cellPotentialMaxSq_nonneg U g P) hg 4
    have hsum := add_three_pow_four_le (localCellEnergy_nonneg U g P)
      (sq_nonneg s) (cellFaceMaxSq_nonneg U g)
    change f g ≤ B*(e g+s^8+h g)
    calc
      _ ≤ ((2:ℝ)^22*(U.m:ℝ)^2*
          (localCellEnergy U g P+s^2+cellFaceMaxSq U g))^4 := by
        exact hp4
      _ = (2:ℝ)^88*(U.m:ℝ)^8*
          (localCellEnergy U g P+s^2+cellFaceMaxSq U g)^4 := by ring
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 88)
            (pow_nonneg (Nat.cast_nonneg U.m) 8))
        dsimp [B,K,e,h]
        calc
          _ ≤ (2:ℝ)^88*(U.m:ℝ)^8 *
              (64*(localCellEnergy U g P^4+(s^2)^4+cellFaceMaxSq U g^4)) := hb
          _ = _ := by ring
  have hE : (∫ a, e (A.toFun a) ∂μ) ≤ CE*s^8 :=
    henergy N U P s hs hN hp hq
  have hH : (∫ a, h (A.toFun a) ∂μ) ≤ CH*(N+1:ℝ)^12 :=
    hheight N U hcard
  have hn := pow_le_pow_left₀ (by positivity : 0 ≤ (N+1:ℝ)) hN 12
  rw [mul_pow, ← pow_mul] at hn
  have hs8 : s^8 ≤ s^24 := pow_le_pow_right₀ hs (by decide)
  change (∫ a, f (A.toFun a) ∂μ) ≤ _
  calc
    _ ≤ ∫ a, B*(e (A.toFun a)+s^8+h (A.toFun a)) ∂μ :=
      integral_mono_ae (A.integrable_comp f)
        (A.integrable_comp (fun g => B*(e g+s^8+h g))) hpoint
    _ = B*((∫ a, e (A.toFun a) ∂μ)+s^8+(∫ a, h (A.toFun a) ∂μ)) := by
      rw [integral_const_mul,
        integral_add (μ := μ) (f := fun a => e (A.toFun a) + s^8)
          (g := fun a => h (A.toFun a))
          ((A.integrable_comp e).add (integrable_const _)) (A.integrable_comp h),
        integral_add (μ := μ) (f := fun a => e (A.toFun a)) (g := fun _ => s^8)
          (A.integrable_comp e) (integrable_const _)]
      simp [μ]
    _ ≤ B*(CE*s^8+s^8+CH*(N+1:ℝ)^12) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hE (le_refl _)) hH) hB
    _ ≤ B*(CE*s^24+s^24+CH*(L^12*s^24)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs8 hCE.le) hs8)
          (mul_le_mul_of_nonneg_left hn hCH.le)) hB
    _ = _ := by dsimp [B]; ring


/-- The two local base-density second moments, with exactly the same
cell field and datum as the potential and energy moments. -/
theorem exists_nativeCellBaseDensities_sq_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      (Fintype.card (Face U) : ℝ) ≤ 4^N →
      1 ≤ s → (N+1 : ℝ) ≤ L*s^2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2*s →
      (∫ a,
        let g := augmentedCellFaceData
          (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U a 0
        vertexInner U (cellBaseEnergyDensity U g P) (cellBaseEnergyDensity U g P) +
          vertexInner U (cellBaseResidualDensity U g P s)
            (cellBaseResidualDensity U g P s)
        ∂(law D).prod (offsetLaw U)) ≤ C*s^8 := by
  obtain ⟨CE,hCE,henergy⟩ :=
    exists_nativeLocalEnergy_even_bound_of_scale D E hradius hcross S 1 L hL
  obtain ⟨CH,hCH,hheight⟩ :=
    exists_nativeCellFaceMaxSq_pow_bound D E hradius hcross S 2
  refine ⟨1024*(1+CH*L^6+CE),by positivity,?_⟩
  intro N U P s hcard hs hN hp hq
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let μ := (law D).prod (offsetLaw U)
  let f : (Face U → ℝ) → ℝ := fun g =>
    vertexInner U (cellBaseEnergyDensity U g P) (cellBaseEnergyDensity U g P) +
      vertexInner U (cellBaseResidualDensity U g P s) (cellBaseResidualDensity U g P s)
  let e : (Face U → ℝ) → ℝ := fun g => localCellEnergy U g P ^ 2
  let h : (Face U → ℝ) → ℝ := fun g => cellFaceMaxSq U g ^ 2
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hs4 : 0 < s^4 := pow_pos hspos _
  have hpoint (g : Face U → ℝ) :
      f g ≤ 1024*(1+(s^4)⁻¹*h g+s^4*e g) := by
    let H := Real.sqrt (cellFaceMaxSq U g)
    have hH : 0 ≤ H := Real.sqrt_nonneg _
    have hH2 : H^2 = cellFaceMaxSq U g := Real.sq_sqrt (cellFaceMaxSq_nonneg U g)
    have hg (z : Face U) : |g z| ≤ H := by
      apply (sq_le_sq₀ (abs_nonneg _) hH).mp
      rw [sq_abs,hH2]
      exact Finset.le_sup' (fun z : Face U => g z^2) (Finset.mem_univ z)
    have hd := cellBaseDensities_vertexSq_le U g P hs hH hg
      (fun j => (datum_component_abs_le_norm (WithLp.fst P) j).trans hp)
      (fun j => (datum_component_abs_le_norm (WithLp.snd P) j).trans hq)
    let X := localCellEnergy U g P
    have hprod : (s^2+H^2)*X ≤
        1+(s^4)⁻¹*(H^2)^2+s^4*X^2 := by
      have h1 : (s^2+H^2)*X ≤
          ((s^2+H^2)^2/(s^4)+s^4*X^2)/2 := by
        have hsq := sq_nonneg ((s^2+H^2)/s^2-s^2*X)
        have he : ((s^2+H^2)/s^2-s^2*X)^2 =
            (s^2+H^2)^2/(s^4)+s^4*X^2-2*(s^2+H^2)*X := by
          field_simp [hspos.ne'] ; ring
        rw [he] at hsq
        linarith only [hsq]
      have h2 : (s^2+H^2)^2 ≤ 2*(s^4+(H^2)^2) := by
        rw [show s ^ 4 = (s ^ 2) ^ 2 by ring]
        exact add_sq_le
      have h3 := div_le_div_of_nonneg_right h2 hs4.le
      have h4 : 2*(s^4+(H^2)^2)/s^4 = 2*(1+(s^4)⁻¹*(H^2)^2) := by
        field_simp [hspos.ne']
      rw [h4] at h3
      linarith only [h1,h3,mul_nonneg hs4.le (sq_nonneg X)]
    change f g ≤ _
    calc
      _ ≤ 1024*(s^2+H^2)*X := hd
      _ ≤ 1024*(1+(s^4)⁻¹*(H^2)^2+s^4*X^2) := by
        have hh := mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 1024)
        linarith only [hh]
      _ = _ := by rw [hH2]
  have hE : (∫ a, e (A.toFun a) ∂μ) ≤ CE*s^4 :=
    henergy N U P s hs hN hp hq
  have hH : (∫ a, h (A.toFun a) ∂μ) ≤ CH*(N+1:ℝ)^6 :=
    hheight N U hcard
  have hn := pow_le_pow_left₀ (by positivity : 0 ≤ (N+1:ℝ)) hN 6
  rw [mul_pow, ← pow_mul] at hn
  have hheight' : (∫ a, h (A.toFun a) ∂μ) ≤ CH*(L^6*s^12) :=
    hH.trans (mul_le_mul_of_nonneg_left hn hCH.le)
  have h1 : 1 ≤ s^8 := one_le_pow₀ hs
  change (∫ a, f (A.toFun a) ∂μ) ≤ _
  calc
    _ ≤ ∫ a, 1024*(1+(s^4)⁻¹*h (A.toFun a)+s^4*e (A.toFun a)) ∂μ :=
      integral_mono (A.integrable_comp f)
        (A.integrable_comp (fun g => 1024*(1+(s^4)⁻¹*h g+s^4*e g)))
        (fun a => hpoint (A.toFun a))
    _ = 1024*(1+(s^4)⁻¹*(∫ a, h (A.toFun a) ∂μ)+
        s^4*(∫ a, e (A.toFun a) ∂μ)) := by
      rw [integral_const_mul,
        integral_add (μ := μ) (f := fun a => 1 + (s^4)⁻¹ * h (A.toFun a))
          (g := fun a => s^4 * e (A.toFun a))
          ((integrable_const (1:ℝ)).add ((A.integrable_comp h).const_mul _))
          ((A.integrable_comp e).const_mul _),
        integral_add (μ := μ) (f := fun _ => (1:ℝ))
          (g := fun a => (s^4)⁻¹ * h (A.toFun a))
          (integrable_const _) ((A.integrable_comp h).const_mul _),
        integral_const_mul, integral_const_mul]
      simp [μ]
    _ ≤ 1024*(s^8+(s^4)⁻¹*(CH*(L^6*s^12))+s^4*(CE*s^4)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left hheight' (inv_nonneg.mpr hs4.le)))
          (mul_le_mul_of_nonneg_left hE hs4.le)) (by norm_num)
    _ = _ := by field_simp [hspos.ne']


/-- Instantiate the deterministic current estimate with the same canonical
residual, actual flux and minimizing fields as the density equations. -/
theorem canonicalCellCurrent_norm_le (U : Rect) (g : Face U → ℝ)
    (P : Datum2) {s : ℝ} (hs : 1 ≤ s)
    (hp : ‖WithLp.fst P‖ ≤ 2) (hq : ‖WithLp.snd P‖ ≤ 2*s) :
    let p := datumConstant U (WithLp.fst P)
    let q := datumConstant U (WithLp.snd P)
    let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
    let R := FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P)
    let J := localFlux U 1 one_pos g P
    let u := (localPotential U 1 one_pos g P).1
    let ψ := canonicalCellResidual U g P
    let H := Real.sqrt (cellFaceMaxSq U g)
    let V := Real.sqrt (cellPotentialMaxSq U g P)
    ‖cellEnergyCurrent U g p q F J R u ψ‖ +
      ‖s⁻¹ • cellResidualCurrent U g p q F J R u ψ‖ ≤
      160*(1+H)*(1+V)*(‖F‖+‖R‖)+4*s*V := by
  dsimp only
  let H := Real.sqrt (cellFaceMaxSq U g)
  let V := Real.sqrt (cellPotentialMaxSq U g P)
  let ψ := canonicalCellResidual U g P
  let u := (localPotential U 1 one_pos g P).1
  let p := datumConstant U (WithLp.fst P)
  let q := datumConstant U (WithLp.snd P)
  let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
  let R := FiniteCell.residual 1 (streamOperator U g)
    (localPrimalMinimizer U 1 one_pos g P)
  let J := localFlux U 1 one_pos g P
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hH2 : H^2 = cellFaceMaxSq U g :=
    Real.sq_sqrt (cellFaceMaxSq_nonneg U g)
  have hV2 : V^2 = cellPotentialMaxSq U g P :=
    Real.sq_sqrt (cellPotentialMaxSq_nonneg U g P)
  have hg (z : Face U) : |g z| ≤ H := by
    apply (sq_le_sq₀ (abs_nonneg _) hH).mp
    rw [sq_abs,hH2]
    exact Finset.le_sup' (fun z : Face U => g z^2) (Finset.mem_univ z)
  have hu (x : Vertex U) : |u x| ≤ V := by
    apply (sq_le_sq₀ (abs_nonneg _) hV).mp
    rw [sq_abs,hV2]
    exact (le_add_of_nonneg_left (sq_nonneg (ψ x))).trans
      (cellPotential_pointwise_sq_le_max U g P x)
  have hψ (x : Vertex U) : |ψ x| ≤ V := by
    apply (sq_le_sq₀ (abs_nonneg _) hV).mp
    rw [sq_abs,hV2]
    exact (le_add_of_nonneg_right (sq_nonneg (u x))).trans
      (cellPotential_pointwise_sq_le_max U g P x)
  have hp' (e : Edge U) : |p e| ≤ 2 := by
    cases e with
    | inl e => exact (datum_component_abs_le_norm (WithLp.fst P) 0).trans hp
    | inr e => exact (datum_component_abs_le_norm (WithLp.fst P) 1).trans hp
  have hqn : ‖q‖ ≤ 2*s := by
    apply (sq_le_sq₀ (norm_nonneg q) (by linarith : 0 ≤ 2*s)).mp
    rw [show ‖q‖^2 = ‖WithLp.snd P‖^2 from
      FiniteCell.Response.Grid.datumConstant_norm_sq U _]
    exact (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 2*s)).mpr hq
  have hF : F = p+gradient U u := gradient_localPotential U 1 one_pos g P
  have hR : R = gradient U ψ := (canonicalCellResidual_gradient U g P).symm
  have hJ : J = R+streamOperator U g F := by
    simp only [J,R,F,localFlux,FiniteCell.residual,inv_one,one_smul] ; abel
  exact cellEnergyResidualCurrent_norm_le U g p q F J R u ψ
    hH hV hs hg hp' (localMinimizer_datum_norm_le_primal U g P)
    hqn hu hψ hF hR hJ

/-- The elementary normalized product estimate for integrating the two
physical currents. The fourth moments of the squared height and squared
potential maxima and the second energy moment suffice. -/
theorem nonnegative_triple_le_fourth_second {a b c : ℝ}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) :
    a*b*c ≤ (a^4+b^4+2*c^2)/4 := by
  have h1 : 2*(a*b)*c ≤ (a*b)^2+c^2 :=
    by linarith only [sq_nonneg (a*b-c)]
  have h2 : 2*(a*b)^2 ≤ a^4+b^4 :=
    by linarith only [sq_nonneg (a^2-b^2)]
  linarith only [h1,h2]

/-- The actual two physical currents, with the second divided by s. -/
def nativeCellCurrentSq (U : Rect) (g : Face U → ℝ) (P : Datum2) (s : ℝ) : ℝ :=
  let p := datumConstant U (WithLp.fst P)
  let q := datumConstant U (WithLp.snd P)
  let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
  let R := FiniteCell.residual 1 (streamOperator U g)
    (localPrimalMinimizer U 1 one_pos g P)
  let J := localFlux U 1 one_pos g P
  let u := (localPotential U 1 one_pos g P).1
  let ψ := canonicalCellResidual U g P
  ‖cellEnergyCurrent U g p q F J R u ψ‖^2 +
    ‖s⁻¹ • cellResidualCurrent U g p q F J R u ψ‖^2

/-- A normalized pointwise majorant for integration of the current moments.
All three factors have uniformly bounded moments at their respective scales. -/
theorem nativeCellCurrentSq_le_normalized (U : Rect) (g : Face U → ℝ)
    (P : Datum2) {s : ℝ} (hs : 1 ≤ s)
    (hp : ‖WithLp.fst P‖ ≤ 2) (hq : ‖WithLp.snd P‖ ≤ 2*s) :
    nativeCellCurrentSq U g P s ≤
      524288*(U.m:ℝ)^2*s^14 *
        (1+((1+cellFaceMaxSq U g)/s^6)^4+
          ((1+cellPotentialMaxSq U g P)/((U.m:ℝ)^2*s^6))^4+
          (localCellEnergy U g P/s^2)^2) := by
  let r : ℝ := U.m
  let H := Real.sqrt (cellFaceMaxSq U g)
  let V := Real.sqrt (cellPotentialMaxSq U g P)
  let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
  let R := FiniteCell.residual 1 (streamOperator U g)
    (localPrimalMinimizer U 1 one_pos g P)
  let X := localCellEnergy U g P
  let D := cellEnergyCurrent U g (datumConstant U (WithLp.fst P))
    (datumConstant U (WithLp.snd P)) F (localFlux U 1 one_pos g P) R
    (localPotential U 1 one_pos g P).1 (canonicalCellResidual U g P)
  let G := s⁻¹ • cellResidualCurrent U g (datumConstant U (WithLp.fst P))
    (datumConstant U (WithLp.snd P)) F (localFlux U 1 one_pos g P) R
    (localPotential U 1 one_pos g P).1 (canonicalCellResidual U g P)
  let a := (1+H^2)/s^6
  let b := (1+V^2)/(r^2*s^6)
  let c := X/s^2
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast U.hm
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hH2 : H^2 = cellFaceMaxSq U g := Real.sq_sqrt (cellFaceMaxSq_nonneg U g)
  have hV2 : V^2 = cellPotentialMaxSq U g P := Real.sq_sqrt (cellPotentialMaxSq_nonneg U g P)
  have hX : 0 ≤ X := localCellEnergy_nonneg U g P
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h := canonicalCellCurrent_norm_le U g P hs hp hq
  change ‖D‖+‖G‖ ≤ 160*(1+H)*(1+V)*(‖F‖+‖R‖)+4*s*V at h
  have hsq := (sq_le_sq₀ (add_nonneg (norm_nonneg D) (norm_nonneg G))
    (by positivity : 0 ≤ 160*(1+H)*(1+V)*(‖F‖+‖R‖)+4*s*V)).mpr h
  have h1 : ‖D‖^2+‖G‖^2 ≤
      2*(160*(1+H)*(1+V)*(‖F‖+‖R‖))^2+2*(4*s*V)^2 := by
    linarith only [hsq,mul_nonneg (norm_nonneg D) (norm_nonneg G),
      sq_nonneg (160*(1+H)*(1+V)*(‖F‖+‖R‖)-4*s*V)]
  have h2 : (1+H)^2 ≤ 2*(1+H^2) := by
    simpa only [one_pow] using (add_sq_le (a := (1 : ℝ)) (b := H))
  have h3 : (1+V)^2 ≤ 2*(1+V^2) := by
    simpa only [one_pow] using (add_sq_le (a := (1 : ℝ)) (b := V))
  have h4 : (‖F‖+‖R‖)^2 ≤ 2*X := add_sq_le
  have hprod := mul_le_mul
    (mul_le_mul h2 h3 (sq_nonneg _) (by positivity))
    h4 (sq_nonneg _) (by positivity)
  have h5 : ‖D‖^2+‖G‖^2 ≤
      409600*(1+H^2)*(1+V^2)*X+32*s^2*V^2 := by
    linarith only [h1,hprod]
  have habc := nonnegative_triple_le_fourth_second ha hb hc
  have hnorm : (1+H^2)*(1+V^2)*X = r^2*s^14*(a*b*c) := by
    dsimp [a,b,c]
    field_simp [hrpos.ne',hspos.ne']
  have hb4 : b ≤ 1+b^4 := by
    by_cases hle : b ≤ 1
    · exact le_add_of_le_of_nonneg hle (pow_nonneg hb 4)
    · have hh : b^1 ≤ b^4 := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hle)) (by decide)
      rw [pow_one] at hh
      exact le_add_of_nonneg_of_le zero_le_one hh
  have hscale : s^8 ≤ s^14 := pow_le_pow_right₀ hs (by decide)
  have hv : s^2*V^2 ≤ r^2*s^14*(1+b^4) := by
    have hbase : s^2*V^2 ≤ r^2*s^8*b := by
      dsimp [b]
      have he : r^2*s^8*((1+V^2)/(r^2*s^6)) = s^2*(1+V^2) := by
        field_simp [hrpos.ne',hspos.ne']
      rw [he]
      linarith only [sq_nonneg s]
    calc
      _ ≤ r^2*s^8*b := hbase
      _ ≤ r^2*s^14*b := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hscale (sq_nonneg r)) hb
      _ ≤ _ := mul_le_mul_of_nonneg_left hb4 (by positivity)
  have hmul : 0 ≤ r^2*s^14 := by positivity
  have hmain := mul_le_mul_of_nonneg_left habc hmul
  have h5' : ‖D‖^2+‖G‖^2 ≤ 409600*(r^2*s^14*(a*b*c))+32*s^2*V^2 := by
    rw [← hnorm]
    linarith only [h5]
  have hres : ‖D‖^2+‖G‖^2 ≤
      524288*r^2*s^14*(1+a^4+b^4+c^2) := by
    have hnonA := mul_nonneg hmul (pow_nonneg ha 4)
    have hnonB := mul_nonneg hmul (pow_nonneg hb 4)
    have hnonC := mul_nonneg hmul (sq_nonneg c)
    linarith only [h5',hmain,hv,hmul,hnonA,hnonB,hnonC]
  change nativeCellCurrentSq U g P s ≤ _
  change ‖D‖^2+‖G‖^2 ≤ _
  dsimp only [a,b,c] at hres
  rw [hH2,hV2] at hres
  exact hres



/-- Uniform second moments of both physical currents on the actual joint
law, with the cell and normalization dependence in qmom. -/
theorem exists_nativeCellCurrentSq_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      U.m = U.n → (Fintype.card (Face U) : ℝ) ≤ 4^N →
      1 ≤ s → (N+1 : ℝ) ≤ L*s^2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2*s →
      (∫ a, nativeCellCurrentSq U (augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
        U a 0) P s ∂(law D).prod (offsetLaw U)) ≤ C*(U.m:ℝ)^2*s^14 := by
  obtain ⟨CE,hCE,henergy⟩ :=
    exists_nativeLocalEnergy_even_bound_of_scale D E hradius hcross S 1 L hL
  obtain ⟨CH,hCH,hheight⟩ := exists_nativeCellFaceMaxSq_pow_bound D E hradius hcross S 4
  obtain ⟨CV,hCV,hpotential⟩ :=
    exists_nativeCellPotentialMaxSq_four_bound D E hradius hcross S L hL
  refine ⟨524288*(1+8*(1+CH*L^12)+8*(1+CV)+CE),by positivity,?_⟩
  intro N U P s hU hcard hs hN hp hq
  let r : ℝ := U.m
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let μ := (law D).prod (offsetLaw U)
  let f : (Face U → ℝ) → ℝ := fun g => nativeCellCurrentSq U g P s
  let H : (Face U → ℝ) → ℝ := fun g => cellFaceMaxSq U g ^ 4
  let V : (Face U → ℝ) → ℝ := fun g => cellPotentialMaxSq U g P ^ 4
  let X : (Face U → ℝ) → ℝ := fun g => localCellEnergy U g P ^ 2
  let a : (Face U → ℝ) → ℝ := fun g => ((1+cellFaceMaxSq U g)/s^6)^4
  let b : (Face U → ℝ) → ℝ := fun g => ((1+cellPotentialMaxSq U g P)/(r^2*s^6))^4
  let c : (Face U → ℝ) → ℝ := fun g => (localCellEnergy U g P/s^2)^2
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast U.hm
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hE : (∫ ω, X (A.toFun ω) ∂μ) ≤ CE*s^4 :=
    henergy N U P s hs hN hp hq
  have hH : (∫ ω, H (A.toFun ω) ∂μ) ≤ CH*(N+1:ℝ)^12 :=
    hheight N U hcard
  have hV : (∫ ω, V (A.toFun ω) ∂μ) ≤ CV*r^8*s^24 :=
    hpotential N U P s hU hcard hs hN hp hq
  have hn := pow_le_pow_left₀ (by positivity : 0 ≤ (N+1:ℝ)) hN 12
  rw [mul_pow, ← pow_mul] at hn
  have hH' := hH.trans (mul_le_mul_of_nonneg_left hn hCH.le)
  have hs24 : 1 ≤ s^24 := one_le_pow₀ hs
  have hr8 : 1 ≤ r^8 := one_le_pow₀ hr
  have hr8s24 : 1 ≤ r^8*s^24 := by
    calc
      1 ≤ r^8 := hr8
      _ ≤ r^8*s^24 := le_mul_of_one_le_right (by positivity) hs24
  have ha (g : Face U → ℝ) : a g ≤ 8*(1+H g)/s^24 := by
    dsimp only [a,H]
    rw [div_pow, ← pow_mul]
    have hh := add_pow_le (by norm_num : (0:ℝ) ≤ 1) (cellFaceMaxSq_nonneg U g) 4
    norm_num at hh
    exact div_le_div_of_nonneg_right hh (by positivity)
  have hb (g : Face U → ℝ) : b g ≤ 8*(1+V g)/(r^8*s^24) := by
    dsimp only [b,V]
    rw [div_pow,mul_pow,← pow_mul,← pow_mul]
    have hh := add_pow_le (by norm_num : (0:ℝ) ≤ 1) (cellPotentialMaxSq_nonneg U g P) 4
    norm_num at hh
    exact div_le_div_of_nonneg_right hh (by positivity)
  have hc (g : Face U → ℝ) : c g = X g/s^4 := by
    dsimp only [c,X]
    rw [div_pow,← pow_mul]
  have hia : (∫ ω, a (A.toFun ω) ∂μ) ≤ 8*(1+CH*L^12) := by
    calc
      _ ≤ ∫ ω, 8*(1+H (A.toFun ω))/s^24 ∂μ :=
        integral_mono (A.integrable_comp a)
          (A.integrable_comp (fun g => 8*(1+H g)/s^24)) (fun ω => ha (A.toFun ω))
      _ = 8*(1+∫ ω, H (A.toFun ω) ∂μ)/s^24 := by
        rw [integral_div,integral_const_mul,integral_add (integrable_const _) (A.integrable_comp H)]
        simp [μ]
      _ ≤ 8*(s^24+CH*(L^12*s^24))/s^24 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hs24 hH') (by norm_num)) (by positivity)
      _ = _ := by field_simp [hspos.ne']
  have hib : (∫ ω, b (A.toFun ω) ∂μ) ≤ 8*(1+CV) := by
    calc
      _ ≤ ∫ ω, 8*(1+V (A.toFun ω))/(r^8*s^24) ∂μ :=
        integral_mono (A.integrable_comp b)
          (A.integrable_comp (fun g => 8*(1+V g)/(r^8*s^24))) (fun ω => hb (A.toFun ω))
      _ = 8*(1+∫ ω, V (A.toFun ω) ∂μ)/(r^8*s^24) := by
        rw [integral_div,integral_const_mul,integral_add (integrable_const _) (A.integrable_comp V)]
        simp [μ]
      _ ≤ 8*(r^8*s^24+CV*r^8*s^24)/(r^8*s^24) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hr8s24 hV) (by norm_num)) (by positivity)
      _ = _ := by field_simp [hrpos.ne',hspos.ne']
  have hic : (∫ ω, c (A.toFun ω) ∂μ) ≤ CE := by
    simp_rw [hc]
    rw [integral_div]
    exact (div_le_iff₀ (pow_pos hspos 4)).mpr hE
  let K : ℝ := 524288*r^2*s^14
  change (∫ ω, f (A.toFun ω) ∂μ) ≤ _
  calc
    _ ≤ ∫ ω, K*(1+a (A.toFun ω)+b (A.toFun ω)+c (A.toFun ω)) ∂μ :=
      integral_mono (A.integrable_comp f)
        (A.integrable_comp (fun g => K*(1+a g+b g+c g)))
        (fun ω => nativeCellCurrentSq_le_normalized U (A.toFun ω) P hs hp hq)
    _ = K*(1+(∫ ω, a (A.toFun ω) ∂μ)+(∫ ω, b (A.toFun ω) ∂μ)+
        (∫ ω, c (A.toFun ω) ∂μ)) := by
      rw [integral_const_mul,
        integral_add (μ := μ) (f := fun ω => 1 + a (A.toFun ω) + b (A.toFun ω))
          (g := fun ω => c (A.toFun ω))
          (((integrable_const (1:ℝ)).add (A.integrable_comp a)).add (A.integrable_comp b))
          (A.integrable_comp c),
        integral_add (μ := μ) (f := fun ω => 1 + a (A.toFun ω))
          (g := fun ω => b (A.toFun ω))
          ((integrable_const (1:ℝ)).add (A.integrable_comp a)) (A.integrable_comp b),
        integral_add (μ := μ) (f := fun _ => (1:ℝ)) (g := fun ω => a (A.toFun ω))
          (integrable_const _) (A.integrable_comp a)]
      simp [μ]
    _ ≤ K*(1+8*(1+CH*L^12)+8*(1+CV)+CE) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add_right hia 1) hib) hic)
        (by dsimp [K]; positivity)
    _ = _ := by dsimp [K,r]; ring


end
end SquareIce.InfiniteVolume.NativeO3PotentialMoments
