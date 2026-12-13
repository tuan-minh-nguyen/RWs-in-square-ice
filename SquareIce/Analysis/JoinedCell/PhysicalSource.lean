import SquareIce.Analysis.JoinedCell.StreamGenerator

set_option warningAsError true

/-!
# Physical source equation on the joined graph

The actual minimizing cell fields at symmetric coefficient one determine
one centred residual potential. Its plus and minus combinations with the
Dirichlet potential define a single function on the joined graph.

We identify every joined test with the two compatible cell tests. The
source on each copy is the same field q - K_g p. This establishes the
source identity at all natural shifted powers, with the actual edge
weights and the signed nonzero-stream generator. The geometric rate bound is obtained from adjacent-face differences, and
the uniform estimate of the physical source is proved below.

Source: paper/main.tex, Lemma lem:cell.maximum, equation qjoin.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce FiniteCell FiniteCell.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.CellMoserConvex

noncomputable section

/-- The source on each of the two copies of the cell. -/
def joinedPhysicalSource (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    Bool × Edge U → ℝ := fun z =>
  (datumConstant U (WithLp.snd P) -
    streamOperator U g (datumConstant U (WithLp.fst P))) z.2

/-- The compatible pair of physical potentials. -/
def joinedPhysicalPotential (U : Rect) (g : Face U → ℝ) (P : Datum2)
    (ψ : Vertex U → ℝ) : JoinedVertex U → ℝ :=
  pairToJoined U (ψ - (localPotential U 1 one_pos g P).1)
    (ψ + (localPotential U 1 one_pos g P).1)

private lemma physicalPotential_boundaryAgree (U : Rect) (g : Face U → ℝ)
    (P : Datum2) (ψ : Vertex U → ℝ) :
    BoundaryAgree U (ψ - (localPotential U 1 one_pos g P).1)
      (ψ + (localPotential U 1 one_pos g P).1) := by
  intro x hx
  change ψ x - (localPotential U 1 one_pos g P).1 x =
    ψ x + (localPotential U 1 one_pos g P).1 x
  rw [(localPotential U 1 one_pos g P).2 x hx]
  ring

/-- The exact pairing of an arbitrary joined test with the common physical
bond source equals the two cell pairings multiplied by the cell area. -/
theorem joinedPhysicalSource_pairing (U : Rect) (g : Face U → ℝ)
    (P : Datum2) (v : JoinedVertex U → ℝ) :
    (∑ z : Bool × Edge U, edgeWeight U z.2 *
      (v (copyVertex U z.1 (rightEndpoint U z.2)) -
        v (copyVertex U z.1 (leftEndpoint U z.2))) *
      joinedPhysicalSource U g P z) =
      area U *
        (inner ℝ (gradient U (fun x => v (copyVertex U true x)))
          (datumConstant U (WithLp.snd P) -
            streamOperator U g (datumConstant U (WithLp.fst P))) +
         inner ℝ (gradient U (fun x => v (copyVertex U false x)))
          (datumConstant U (WithLp.snd P) -
            streamOperator U g (datumConstant U (WithLp.fst P)))) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [inner_eq_edgeInner]
  unfold edgeInner
  have hn (a b : ℝ) : area U * ((area U)⁻¹ * a + (area U)⁻¹ * b) = a + b := by
    field_simp [area_ne_zero U]
  rw [hn]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _
    simp only [gradient_eq_endpoints, joinedPhysicalSource]
  · apply Finset.sum_congr rfl
    intro e _
    simp only [gradient_eq_endpoints, joinedPhysicalSource]

/-- There is one centred physical potential satisfying the joined source
equation for every test, not a separate choice for each exponent. -/
theorem exists_centered_joinedPhysicalSource (U : Rect) (g : Face U → ℝ)
    (P : Datum2) :
    ∃ ψ : Vertex U → ℝ, vertexMean U ψ = 0 ∧
      gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) ∧
      ∀ v : JoinedVertex U → ℝ,
        -(∑ x, joinedWeight U x * v x *
          generatorIncrement (joinedStreamGenerator U g)
            (joinedPhysicalPotential U g P ψ) x) =
        ∑ z : Bool × Edge U, edgeWeight U z.2 *
          (v (copyVertex U z.1 (rightEndpoint U z.2)) -
            v (copyVertex U z.1 (leftEndpoint U z.2))) *
          joinedPhysicalSource U g P z := by
  obtain ⟨ψ, hmean, hgrad, htest⟩ :=
    qjoin_at_one_centered_forall_tests U g P
  refine ⟨ψ, hmean, hgrad, ?_⟩
  intro v
  let vp : Vertex U → ℝ := fun x => v (copyVertex U true x)
  let vm : Vertex U → ℝ := fun x => v (copyVertex U false x)
  have hB : BoundaryAgree U vm vp := by
    intro x hx
    simp [vm, vp, copyVertex, hx]
  have h := htest vp vm hB
  rw [joinedStreamGenerator_pairing_eq, joinedPhysicalSource_pairing]
  have hplus : (fun x => joinedPhysicalPotential U g P ψ (copyVertex U true x)) =
      ψ + (localPotential U 1 one_pos g P).1 := by
    funext x
    exact pairToJoined_copy_true U (physicalPotential_boundaryAgree U g P ψ) x
  have hminus : (fun x => joinedPhysicalPotential U g P ψ (copyVertex U false x)) =
      ψ - (localPotential U 1 one_pos g P).1 := by
    funext x
    rfl
  rw [hplus, hminus]
  simp only [inner_add_right, inner_sub_right] at h
  rw [streamOperator_inner, streamOperator_inner] at h
  simp only [inner_eq_edgeInner] at h
  change area U *
      (edgeInner U (gradient U vp)
          (gradient U (ψ + (localPotential U 1 one_pos g P).1)) +
        streamForm U g (gradient U vp)
          (gradient U (ψ + (localPotential U 1 one_pos g P).1)) +
        (edgeInner U (gradient U vm)
          (gradient U (ψ - (localPotential U 1 one_pos g P).1)) -
        streamForm U g (gradient U vm)
          (gradient U (ψ - (localPotential U 1 one_pos g P).1)))) = _
  simp only [← inner_eq_edgeInner, inner_sub_right] at h ⊢
  have he := congrArg (fun a : ℝ => 2 * area U * a) h
  nlinarith only [he]

/-- The nonlinear source tests used in the Moser iteration are all available
for the same physical potential and bond source. -/
theorem exists_centered_joinedPhysicalSource_all_powers
    (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    ∃ ψ : Vertex U → ℝ, vertexMean U ψ = 0 ∧
      gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) ∧
      ∀ (n : ℕ) (b : ℝ),
        -(∑ x, joinedWeight U x *
          phiDeriv n b (joinedPhysicalPotential U g P ψ x) *
          generatorIncrement (joinedStreamGenerator U g)
            (joinedPhysicalPotential U g P ψ) x) =
        bondDerivativeSource U n b (joinedPhysicalPotential U g P ψ)
          (joinedPhysicalSource U g P) := by
  obtain ⟨ψ, hm, hg, h⟩ := exists_centered_joinedPhysicalSource U g P
  refine ⟨ψ, hm, hg, ?_⟩
  intro n b
  exact h (fun x => phiDeriv n b (joinedPhysicalPotential U g P ψ x))

/-- Testing against one positive edge avoids a factor depending on the
number of faces. The sum of its two plaquette averages is its exact
edge weight, including boundary half-weights. -/
theorem streamOperator_constantField_abs_le (U : Rect)
    (g : Face U → ℝ) (p : Fin 2 → ℝ) {H M : ℝ}
    (hH : 0 ≤ H) (_hM : 0 ≤ M)
    (hg : ∀ z, |g z| ≤ H) (hp : ∀ j, |p j| ≤ M)
    (e : Edge U) :
    |streamOperator U g (constantField U p) e| ≤ 2 * H * M := by
  classical
  let F : EdgeField U := fun z => if z = e then 1 else 0
  let K := streamOperator U g (constantField U p)
  have hf (z : Edge U) : 0 ≤ F z := by
    dsimp [F]
    split <;> norm_num
  have ha (z : Face U) : 0 ≤ faceA U F z := by
    unfold faceA
    exact div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num)
  have hb (z : Face U) : 0 ≤ faceB U F z := by
    unfold faceB
    exact div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num)
  have hsum :
      (∑ z : Face U, (faceA U F z + faceB U F z)) = edgeWeight U e := by
    rw [Finset.sum_add_distrib, sum_faceA, sum_faceB]
    cases e with
    | inl e =>
      have h₁ : (∑ z : HEdge U, coordWeight U.n z.2 * F (Sum.inl z)) =
          coordWeight U.n e.2 := by
        rw [Finset.sum_eq_single e]
        · simp [F]
        · intro z _ hz
          simp [F, hz]
        · simp
      have h₂ : (∑ z : VEdge U, coordWeight U.m z.1 * F (Sum.inr z)) = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        simp [F]
      rw [h₁, h₂, add_zero]
      rfl
    | inr e =>
      have h₁ : (∑ z : HEdge U, coordWeight U.n z.2 * F (Sum.inl z)) = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        simp [F]
      have h₂ : (∑ z : VEdge U, coordWeight U.m z.1 * F (Sum.inr z)) =
          coordWeight U.m e.1 := by
        rw [Finset.sum_eq_single e]
        · simp [F]
        · intro z _ hz
          simp [F, hz]
        · simp
      rw [h₁, h₂, zero_add]
      rfl
  have hconstA (z : Face U) : faceA U (constantField U p) z = p 0 := by
    simp only [faceA, constantField_h]
    ring
  have hconstB (z : Face U) : faceB U (constantField U p) z = p 1 := by
    simp only [faceB, constantField_v]
    ring
  have hinner : inner ℝ F K =
      (area U)⁻¹ * (edgeWeight U e * K e) := by
    rw [inner_eq_edgeInner]
    unfold edgeInner
    congr 1
    rw [Finset.sum_eq_single e]
    · simp [F]
    · intro z _ hz
      simp [F, hz]
    · simp
  have hpair : area U * streamForm U g F (constantField U p) =
      edgeWeight U e * K e := by
    have he : streamForm U g F (constantField U p) =
        (area U)⁻¹ * (edgeWeight U e * K e) := by
      rw [← streamOperator_inner]
      exact hinner
    rw [he]
    field_simp [area_ne_zero U]
  have ht (z : Face U) :
      |g z * (faceA U F z * p 1 - faceB U F z * p 0)| ≤
        H * M * (faceA U F z + faceB U F z) := by
    have hd : |faceA U F z * p 1 - faceB U F z * p 0| ≤
        M * (faceA U F z + faceB U F z) := by
      calc
        _ ≤ |faceA U F z * p 1| + |faceB U F z * p 0| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            (abs_add_le (faceA U F z * p 1) (-(faceB U F z * p 0)))
        _ = faceA U F z * |p 1| + faceB U F z * |p 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (ha z), abs_of_nonneg (hb z)]
        _ ≤ faceA U F z * M + faceB U F z * M :=
          add_le_add (mul_le_mul_of_nonneg_left (hp 1) (ha z))
            (mul_le_mul_of_nonneg_left (hp 0) (hb z))
        _ = _ := by ring
    rw [abs_mul]
    calc
      |g z| * |faceA U F z * p 1 - faceB U F z * p 0| ≤
          H * (M * (faceA U F z + faceB U F z)) :=
        mul_le_mul (hg z) hd (abs_nonneg _) hH
      _ = H * M * (faceA U F z + faceB U F z) := by ring
  have hsumabs :
      |∑ z : Face U, g z * (faceA U F z * p 1 - faceB U F z * p 0)| ≤
        H * M * edgeWeight U e := by
    calc
      _ ≤ ∑ z : Face U, |g z * (faceA U F z * p 1 - faceB U F z * p 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : Face U, H * M * (faceA U F z + faceB U F z) :=
        Finset.sum_le_sum (fun z _ => ht z)
      _ = _ := by rw [← Finset.mul_sum, hsum]
  have hcoeff : area U * (-(2 / area U)) = -2 := by
    field_simp [area_ne_zero U]
  have hval : edgeWeight U e * K e =
      -2 * ∑ z : Face U, g z * (faceA U F z * p 1 - faceB U F z * p 0) := by
    rw [← hpair]
    unfold streamForm
    rw [← mul_assoc, hcoeff]
    simp only [hconstA, hconstB]
  have hbound := congrArg abs hval
  simp only [abs_mul, abs_of_nonneg (edgeWeight_pos U e).le, show |(-2 : ℝ)| = 2 by norm_num] at hbound
  apply le_of_mul_le_mul_left _ (edgeWeight_pos U e)
  change edgeWeight U e * |K e| ≤ edgeWeight U e * (2 * H * M)
  rw [hbound]
  have hm := mul_le_mul_of_nonneg_left hsumabs (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [hm]

/-- The actual source on either copy has a uniform edge bound. No geometric
assumption on the gradient of the stream is needed for this estimate. -/
theorem joinedPhysicalSource_abs_le (U : Rect) (g : Face U → ℝ)
    (P : Datum2) {H M N : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hg : ∀ z, |g z| ≤ H)
    (hp : ∀ j, |(WithLp.fst P).ofLp j| ≤ M)
    (hq : ∀ j, |(WithLp.snd P).ofLp j| ≤ N)
    (z : Bool × Edge U) :
    |joinedPhysicalSource U g P z| ≤ N + 2 * H * M := by
  let p := (WithLp.fst P).ofLp
  let q := (WithLp.snd P).ofLp
  have hK := streamOperator_constantField_abs_le U g p hH hM hg hp z.2
  have hq' : |constantField U q z.2| ≤ N := by
    rcases z with ⟨s, e⟩
    cases e with
    | inl e => exact hq 0
    | inr e => exact hq 1
  change |constantField U q z.2 - streamOperator U g (constantField U p) z.2| ≤ _
  calc
    _ ≤ |constantField U q z.2| + |streamOperator U g (constantField U p) z.2| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (constantField U q z.2) (-(streamOperator U g (constantField U p) z.2)))
    _ ≤ _ := add_le_add hq' hK


/-- The all-test equation for a field also determines the source for its
negative. The generator and the two-copy masses remain unchanged. -/
theorem joinedSource_negative_power (U : Rect) (g : Face U → ℝ)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (h : ∀ v : JoinedVertex U → ℝ,
      -(∑ x, joinedWeight U x * v x *
        generatorIncrement (joinedStreamGenerator U g) f x) =
      ∑ z : Bool × Edge U, edgeWeight U z.2 *
        (v (copyVertex U z.1 (rightEndpoint U z.2)) -
          v (copyVertex U z.1 (leftEndpoint U z.2))) * B z)
    (n : ℕ) (b : ℝ) :
    -(∑ x, joinedWeight U x * phiDeriv n b (-f x) *
      generatorIncrement (joinedStreamGenerator U g) (fun x => -f x) x) =
      bondDerivativeSource U n b (fun x => -f x) (fun z => -B z) := by
  have hinc (x : JoinedVertex U) :
      generatorIncrement (joinedStreamGenerator U g) (fun y => -f y) x =
        -generatorIncrement (joinedStreamGenerator U g) f x := by
    unfold generatorIncrement
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have he := h (fun x => phiDeriv n b (-f x))
  unfold bondDerivativeSource
  simp only [hinc, mul_neg, Finset.sum_neg_distrib, neg_neg]
  linarith only [he]

private lemma joinedShiftPowerMoment_two_le_abs (U : Rect) (b : ℝ)
    (hb : 0 < b) (f : JoinedVertex U → ℝ) :
    joinedShiftPowerMoment U 2 b f ≤
      2 * (∑ x, joinedWeight U x * f x ^ 2) + 4 * area U * b ^ 2 := by
  have hpoint (x : JoinedVertex U) :
      shift b (f x) ^ 2 ≤ 2 * f x ^ 2 + 2 * b ^ 2 := by
    have hmax : max (f x) 0 ≤ |f x| :=
      max_le (le_abs_self _) (abs_nonneg _)
    have hle : shift b (f x) ≤ |f x| + b := by
      unfold shift
      linarith
    have hs := (sq_le_sq₀ (shift_nonneg hb _) (by positivity)).mpr hle
    nlinarith only [hs, sq_nonneg (|f x| - b), sq_abs (f x)]
  unfold joinedShiftPowerMoment
  calc
    _ ≤ ∑ x, joinedWeight U x * (2 * f x ^ 2 + 2 * b ^ 2) :=
      Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_left (hpoint x) (joinedWeight_pos U x).le)
    _ = 2 * (∑ x, joinedWeight U x * f x ^ 2) +
        4 * area U * b ^ 2 := by
      have he (x : JoinedVertex U) :
          joinedWeight U x * (2 * f x ^ 2 + 2 * b ^ 2) =
            2 * (joinedWeight U x * f x ^ 2) + (2 * b ^ 2) * joinedWeight U x := by
        ring
      simp_rw [he]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        total_joinedWeight]
      ring

/-- Two-sided maximum estimate on the actual joined stream graph, conditional
only on the geometric rate bound and the stated all-test source equation.
The same generator and field are used at every exponent and for both signs. -/
theorem joinedMoser_abs_sq_le_of_stream_source
    (U : Rect) (hU : U.m = U.n) (g : Face U → ℝ)
    (hrate : ∀ x y, x ≠ y →
      |joinedStreamRate U g x y| ≤ joinedConductance U x y)
    {b β : ℝ} (hb : 0 < b) (hβ : 0 ≤ β)
    (hshift : (U.m : ℝ) * β ≤ b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (h : ∀ v : JoinedVertex U → ℝ,
      -(∑ x, joinedWeight U x * v x *
        generatorIncrement (joinedStreamGenerator U g) f x) =
      ∑ z : Bool × Edge U, edgeWeight U z.2 *
        (v (copyVertex U z.1 (rightEndpoint U z.2)) -
          v (copyVertex U z.1 (leftEndpoint U z.2))) * B z)
    (x : JoinedVertex U) :
    f x ^ 2 ≤ (2 : ℝ) ^ 17 *
      ((2 * area U)⁻¹ * (∑ z, joinedWeight U z * f z ^ 2) + b ^ 2) := by
  have hplus := joinedMoser_shift_sq_le_of_generator U hU hb hβ hshift
    (joinedStreamGenerator U g)
    (joinedStreamGenerator_offDiag_nonneg_of_bound U g hrate)
    (joinedStreamGenerator_row U g) (joinedStreamGenerator_col U g)
    f B hB (fun n =>
      weightedHalfPowerSum_joinedStream_eq_two_bondHalfPowerSum U g (n + 1) b f)
    (fun n => h (fun z => phiDeriv (n + 1) b (f z))) x
  have hnegB (z : Bool × Edge U) : |(-B z)| ≤ β := by
    simpa only [abs_neg] using hB z
  have hminus := joinedMoser_shift_sq_le_of_generator U hU hb hβ hshift
    (joinedStreamGenerator U g)
    (joinedStreamGenerator_offDiag_nonneg_of_bound U g hrate)
    (joinedStreamGenerator_row U g) (joinedStreamGenerator_col U g)
    (fun z => -f z) (fun z => -B z) hnegB (fun n =>
      weightedHalfPowerSum_joinedStream_eq_two_bondHalfPowerSum U g
        (n + 1) b (fun z => -f z))
    (fun n => joinedSource_negative_power U g f B h (n + 1) b) x
  have hnormalize (F : JoinedVertex U → ℝ) :
      (2 : ℝ) ^ 16 * ((2 * area U)⁻¹ * joinedShiftPowerMoment U 2 b F) ≤
        (2 : ℝ) ^ 17 *
          ((2 * area U)⁻¹ * (∑ z, joinedWeight U z * F z ^ 2) + b ^ 2) := by
    have hm := joinedShiftPowerMoment_two_le_abs U b hb F
    have hi : 0 ≤ (2 * area U)⁻¹ := by
      exact inv_nonneg.mpr (mul_nonneg (by norm_num) (area_pos U).le)
    have hp := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ (2 : ℝ) ^ 16 * (2 * area U)⁻¹ by positivity)
    calc
      _ ≤ (2 : ℝ) ^ 16 * (2 * area U)⁻¹ *
          (2 * (∑ z, joinedWeight U z * F z ^ 2) + 4 * area U * b ^ 2) := by
        simpa only [mul_assoc] using hp
      _ = _ := by
        field_simp [area_ne_zero U]; ring
  by_cases hx : 0 ≤ f x
  · have hle : f x ≤ shift b (f x) := by
      unfold shift
      rw [max_eq_left hx]
      linarith
    exact ((sq_le_sq₀ hx (shift_nonneg hb _)).mpr hle).trans
      (hplus.trans (hnormalize f))
  · have hnx : 0 ≤ -f x := by linarith
    have hle : -f x ≤ shift b (-f x) := by
      unfold shift
      rw [max_eq_left hnx]
      linarith
    have he := ((sq_le_sq₀ hnx (shift_nonneg hb _)).mpr hle).trans
      (hminus.trans (hnormalize (fun z => -f z)))
    simpa only [neg_sq] using he

/-- The physical centred residual and Dirichlet potential satisfy the
two-sided joined maximum estimate once the masked rate bound is proved.
The shift may be any positive number above the stated source bound times
the side length. -/
theorem exists_centered_joinedPhysicalMaximum_of_rate_bound
    (U : Rect) (hU : U.m = U.n) (g : Face U → ℝ) (P : Datum2)
    (hrate : ∀ x y, x ≠ y →
      |joinedStreamRate U g x y| ≤ joinedConductance U x y)
    {H M N b : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hg : ∀ z, |g z| ≤ H)
    (hp : ∀ j, |(WithLp.fst P).ofLp j| ≤ M)
    (hq : ∀ j, |(WithLp.snd P).ofLp j| ≤ N)
    (hb : 0 < b) (hshift : (U.m : ℝ) * (N + 2 * H * M) ≤ b) :
    ∃ ψ : Vertex U → ℝ, vertexMean U ψ = 0 ∧
      gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) ∧
      ∀ x : JoinedVertex U,
        joinedPhysicalPotential U g P ψ x ^ 2 ≤ (2 : ℝ) ^ 17 *
          ((2 * area U)⁻¹ *
            (∑ z, joinedWeight U z * joinedPhysicalPotential U g P ψ z ^ 2) + b ^ 2) := by
  obtain ⟨ψ, hm, hgψ, ht⟩ := exists_centered_joinedPhysicalSource U g P
  refine ⟨ψ, hm, hgψ, ?_⟩
  intro x
  exact joinedMoser_abs_sq_le_of_stream_source U hU g hrate hb
    (by positivity : 0 ≤ N + 2 * H * M) hshift
    (joinedPhysicalPotential U g P ψ) (joinedPhysicalSource U g P)
    (joinedPhysicalSource_abs_le U g P hH hM hg hp hq) ht x


/-- Exact normalized second moment of the physical two-copy potential.
The residual and Dirichlet contributions have no mixed term. -/
theorem joinedPhysicalPotential_normalized_sq (U : Rect)
    (g : Face U → ℝ) (P : Datum2) (ψ : Vertex U → ℝ) :
    (2 * area U)⁻¹ * (∑ z, joinedWeight U z *
      joinedPhysicalPotential U g P ψ z ^ 2) =
      (area U)⁻¹ *
        (FiniteCell.Response.Grid.vertexSq U ψ +
          FiniteCell.Response.Grid.vertexSq U (localPotential U 1 one_pos g P).1) := by
  let u := (localPotential U 1 one_pos g P).1
  have h := orderedVertexMoment_pairToJoined_eq_two_vertexSq U
    (ψ - u) (ψ + u) (physicalPotential_boundaryAgree U g P ψ)
  change (∑ z, joinedWeight U z * joinedPhysicalPotential U g P ψ z ^ 2) =
    FiniteCell.Response.Grid.vertexSq U (ψ - u) +
    FiniteCell.Response.Grid.vertexSq U (ψ + u) at h
  have hsum : FiniteCell.Response.Grid.vertexSq U (ψ - u) +
      FiniteCell.Response.Grid.vertexSq U (ψ + u) =
      2 * (FiniteCell.Response.Grid.vertexSq U ψ +
        FiniteCell.Response.Grid.vertexSq U u) := by
    unfold FiniteCell.Response.Grid.vertexSq
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [h, hsum]
  field_simp [area_ne_zero U]; ring

/-- Remove the positive shift without changing the potential or introducing
a separate choice of potential for each shift. The proof uses a positive
square root of the midpoint between the two squared bounds. -/
private lemma o3_remove_positive_shift (A E t : ℝ) (ht : 0 ≤ t)
    (h : ∀ b : ℝ, 0 < b → t ≤ b → A ≤ (2 : ℝ) ^ 17 * (E + b ^ 2)) :
    A ≤ (2 : ℝ) ^ 17 * (E + t ^ 2) := by
  let C : ℝ := (2 : ℝ) ^ 17
  change A ≤ C * (E + t ^ 2)
  by_contra! hn
  have hC : 0 < C := by dsimp [C]; positivity
  let d := (A - C * (E + t ^ 2)) / (2 * C)
  have hd : 0 < d := div_pos (sub_pos.mpr hn) (by positivity)
  let b := Real.sqrt (t ^ 2 + d)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hs : b ^ 2 = t ^ 2 + d := Real.sq_sqrt (by positivity)
  have htb : t ≤ b :=
    (sq_le_sq₀ ht hb.le).mp (by linarith only [hs, hd])
  have hh := h b hb htb
  change A ≤ C * (E + b ^ 2) at hh
  rw [hs] at hh
  have he : 2 * C * d = A - C * (E + t ^ 2) := by
    dsimp [d]
    field_simp [hC.ne']
  nlinarith only [hh, he, hn]

/-- Squared maximum estimate for the two original cell potentials under the
unit adjacent-face bound. The centred residual is chosen before the shift
and the vertex; the conclusion also covers a zero source bound. -/
theorem exists_centered_cellMaximum_sq_of_adjacent_faces
    (U : Rect) (hU : U.m = U.n) (g : Face U → ℝ) (P : Datum2)
    (hgrad : ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val + 1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val + 1 = w.1.val) → |g w - g z| ≤ 1)
    {H M N : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hg : ∀ z, |g z| ≤ H)
    (hp : ∀ j, |(WithLp.fst P).ofLp j| ≤ M)
    (hq : ∀ j, |(WithLp.snd P).ofLp j| ≤ N) :
    ∃ ψ : Vertex U → ℝ, vertexMean U ψ = 0 ∧
      gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) ∧
      ∀ x : Vertex U,
        ψ x ^ 2 + (localPotential U 1 one_pos g P).1 x ^ 2 ≤
          (2 : ℝ) ^ 17 *
            ((area U)⁻¹ * (FiniteCell.Response.Grid.vertexSq U ψ +
              FiniteCell.Response.Grid.vertexSq U (localPotential U 1 one_pos g P).1) +
              ((U.m : ℝ) * (N + 2 * H * M)) ^ 2) := by
  obtain ⟨ψ, hm, hgψ, htest⟩ := exists_centered_joinedPhysicalSource U g P
  refine ⟨ψ, hm, hgψ, ?_⟩
  let u := (localPotential U 1 one_pos g P).1
  let f := joinedPhysicalPotential U g P ψ
  let β := N + 2 * H * M
  let t : ℝ := (U.m : ℝ) * β
  let E := (area U)⁻¹ * (FiniteCell.Response.Grid.vertexSq U ψ +
    FiniteCell.Response.Grid.vertexSq U u)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hmoment : (2 * area U)⁻¹ * (∑ z, joinedWeight U z * f z ^ 2) = E :=
    joinedPhysicalPotential_normalized_sq U g P ψ
  have hrate : ∀ x y, x ≠ y → |joinedStreamRate U g x y| ≤ joinedConductance U x y :=
    fun x y _ => joinedStreamRate_abs_le_of_adjacent_faces U g hgrad x y
  have hf (z : JoinedVertex U) : f z ^ 2 ≤ (2 : ℝ) ^ 17 * (E + t ^ 2) := by
    apply o3_remove_positive_shift _ _ _ ht
    intro b hb htb
    have h := joinedMoser_abs_sq_le_of_stream_source U hU g hrate hb hβ htb
      f (joinedPhysicalSource U g P)
      (joinedPhysicalSource_abs_le U g P hH hM hg hp hq) htest z
    rw [hmoment] at h
    exact h
  intro x
  have hplus : f (copyVertex U true x) = ψ x + u x :=
    pairToJoined_copy_true U (physicalPotential_boundaryAgree U g P ψ) x
  have hminus : f (copyVertex U false x) = ψ x - u x := rfl
  have hp' := hf (copyVertex U true x)
  have hm' := hf (copyVertex U false x)
  rw [hplus] at hp'
  rw [hminus] at hm'
  change ψ x ^ 2 + u x ^ 2 ≤ (2 : ℝ) ^ 17 * (E + t ^ 2)
  nlinarith only [hp', hm']

/-- Pointwise all-pairs form of the manuscript's qmax estimate. Since the
original cell is finite and nonempty, this controls the sum of the two
separate maxima, not merely the maximum of a pointwise sum. -/
theorem exists_centered_cellMaximum_of_adjacent_faces
    (U : Rect) (hU : U.m = U.n) (g : Face U → ℝ) (P : Datum2)
    (hgrad : ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val + 1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val + 1 = w.1.val) → |g w - g z| ≤ 1)
    {H M N : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hg : ∀ z, |g z| ≤ H)
    (hp : ∀ j, |(WithLp.fst P).ofLp j| ≤ M)
    (hq : ∀ j, |(WithLp.snd P).ofLp j| ≤ N) :
    ∃ ψ : Vertex U → ℝ, vertexMean U ψ = 0 ∧
      gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) ∧
      ∀ x y : Vertex U,
        |(localPotential U 1 one_pos g P).1 x| + |ψ y| ≤
          (2 : ℝ) ^ 10 * ((U.m : ℝ) * (N + 2 * H * M) +
            Real.sqrt ((area U)⁻¹ *
              FiniteCell.Response.Grid.vertexSq U (localPotential U 1 one_pos g P).1) +
            Real.sqrt ((area U)⁻¹ * FiniteCell.Response.Grid.vertexSq U ψ)) := by
  obtain ⟨ψ, hm, hgψ, hmax⟩ :=
    exists_centered_cellMaximum_sq_of_adjacent_faces U hU g P hgrad hH hM hN hg hp hq
  refine ⟨ψ, hm, hgψ, ?_⟩
  let u := (localPotential U 1 one_pos g P).1
  let t : ℝ := (U.m : ℝ) * (N + 2 * H * M)
  let a := Real.sqrt ((area U)⁻¹ * FiniteCell.Response.Grid.vertexSq U u)
  let c := Real.sqrt ((area U)⁻¹ * FiniteCell.Response.Grid.vertexSq U ψ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hmoment (v : Vertex U → ℝ) :
      0 ≤ (area U)⁻¹ * FiniteCell.Response.Grid.vertexSq U v := by
    apply mul_nonneg (inv_nonneg.mpr (area_pos U).le)
    unfold FiniteCell.Response.Grid.vertexSq
    exact Finset.sum_nonneg fun z _ => by
      simpa only [mul_assoc, pow_two] using
        (mul_nonneg (vertexWeight_pos U z).le (sq_nonneg (v z)))
  have ha2 : a ^ 2 = (area U)⁻¹ * FiniteCell.Response.Grid.vertexSq U u :=
    Real.sq_sqrt (hmoment u)
  have hc2 : c ^ 2 = (area U)⁻¹ * FiniteCell.Response.Grid.vertexSq U ψ :=
    Real.sq_sqrt (hmoment ψ)
  have hbase : (area U)⁻¹ * (FiniteCell.Response.Grid.vertexSq U ψ +
      FiniteCell.Response.Grid.vertexSq U u) + t ^ 2 ≤ (t + a + c) ^ 2 := by
    rw [mul_add, ← ha2, ← hc2]
    nlinarith only [mul_nonneg ht ha, mul_nonneg ht hc, mul_nonneg ha hc]
  have hconst : (2 : ℝ) ^ 17 * ((area U)⁻¹ *
      (FiniteCell.Response.Grid.vertexSq U ψ +
        FiniteCell.Response.Grid.vertexSq U u) + t ^ 2) ≤
      ((2 : ℝ) ^ 9 * (t + a + c)) ^ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ 17 * (t + a + c) ^ 2 :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (t + a + c)]
  intro x y
  have hx := (hmax x).trans hconst
  have hy := (hmax y).trans hconst
  have hu2 : |u x| ^ 2 ≤ ((2 : ℝ) ^ 9 * (t + a + c)) ^ 2 := by
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg (ψ x))).trans hx
  have hψ2 : |ψ y| ^ 2 ≤ ((2 : ℝ) ^ 9 * (t + a + c)) ^ 2 := by
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg (u y))).trans hy
  have hnon : 0 ≤ (2 : ℝ) ^ 9 * (t + a + c) := by positivity
  have hu := (sq_le_sq₀ (abs_nonneg (u x)) hnon).mp hu2
  have hψ := (sq_le_sq₀ (abs_nonneg (ψ y)) hnon).mp hψ2
  change |u x| + |ψ y| ≤ (2 : ℝ) ^ 10 * (t + a + c)
  linarith only [hu, hψ]


/-- Restriction to the actual offset cell preserves the unit difference
bound of the full-plane field. The two incident faces are represented by
their translated lattice positions, with no periodic wrap. -/
theorem cellFaceData_adjacent_bound (U : Rect) (θ : GridOffset U)
    (x : SquareIce.InfiniteVolume.Lattice) (H : SquareIce.InfiniteVolume.Lattice → ℝ)
    (hH : ∀ v w, SquareIce.Adjacent v w → |H w - H v| ≤ 1)
    (z w : Face U)
    (h : (z.1 = w.1 ∧ z.2.val + 1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val + 1 = w.1.val)) :
    |cellFaceData U θ x H w - cellFaceData U θ x H z| ≤ 1 := by
  let o := cellAnchor U θ x
  change |H (o + ((w.1.val : ℤ), (w.2.val : ℤ))) -
    H (o + ((z.1.val : ℤ), (z.2.val : ℤ)))| ≤ 1
  apply hH
  rcases h with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
  · refine Or.inr (Or.inr (Or.inl ?_))
    have hh : (w.2.val : ℤ) = (z.2.val : ℤ) + 1 := by exact_mod_cast h₂.symm
    apply Prod.ext
    · change o.1 + (w.1.val : ℤ) = o.1 + (z.1.val : ℤ) + 0
      rw [h₁]
      ring
    · change o.2 + (w.2.val : ℤ) = o.2 + (z.2.val : ℤ) + 1
      rw [hh]
      ring
  · refine Or.inl ?_
    have hh : (w.1.val : ℤ) = (z.1.val : ℤ) + 1 := by exact_mod_cast h₁.symm
    apply Prod.ext
    · change o.1 + (w.1.val : ℤ) = o.1 + (z.1.val : ℤ) + 1
      rw [hh]
      ring
    · change o.2 + (w.2.val : ℤ) = o.2 + (z.2.val : ℤ) + 0
      rw [h₂]
      ring

/-- The same restriction applies to the finite-range field in the stationary
cell construction, at its actual environment and grid offset. -/
theorem fieldCellFaceData_adjacent_bound (G : FiniteRangeFaceField) (U : Rect)
    (a : Environment × GridOffset U) (x : SquareIce.InfiniteVolume.Lattice)
    (hG : ∀ v w, SquareIce.Adjacent v w →
      |G.data.toFun a.1 w - G.data.toFun a.1 v| ≤ 1)
    (z w : Face U)
    (h : (z.1 = w.1 ∧ z.2.val + 1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val + 1 = w.1.val)) :
    |fieldCellFaceData G U a x w - fieldCellFaceData G U a x z| ≤ 1 :=
  cellFaceData_adjacent_bound U a.2 x (G.data.toFun a.1) hG z w h

end

end SquareIce.CellGrid.Rect
