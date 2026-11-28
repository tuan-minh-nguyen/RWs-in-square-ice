import SquareIce.TorusLimit.Entropy.BoxEntropy

open scoped BigOperators Topology
open Filter Set Topology
open SquareIce Environment Environment.Torus
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

namespace SquareIce.TorusLimit.Entropy

open SquareIce.TorusLimit

noncomputable section

/-- Positive even side length used by all three torus sequences. -/
def evenTorusSide (k : ℕ) : ℕ := 2 * (k + 1)

@[simp] theorem evenTorusSide_pos (k : ℕ) : 0 < evenTorusSide k := by
  unfold evenTorusSide
  omega

instance evenTorusSideNeZero (k : ℕ) : NeZero (evenTorusSide k) := ⟨evenTorusSide_pos k |>.ne'⟩

/-- Decompose an even torus period into `2*q` boxes of side `m` and an even
padding shorter than `2*m`. -/
theorem exists_even_box_decomposition (N m : ℕ) (hN : Even N) (hm : 0 < m)
    (hmN : 2 * m ≤ N) :
    ∃ q k : ℕ, 0 < q ∧ k < m ∧ N = 2 * q * m + 2 * k := by
  have hm0 : 0 < 2 * m := Nat.mul_pos (by decide) hm
  have hmod := Nat.div_add_mod N (2 * m)
  have hdvdN : 2 ∣ N := hN.two_dvd
  have hdvdMain : 2 ∣ (2 * m) * (N / (2 * m)) := by
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl 2) m) _
  have hdvdRem : 2 ∣ N % (2 * m) := by
    have hsub : N - (2 * m) * (N / (2 * m)) = N % (2 * m) := by omega
    rw [← hsub]
    exact Nat.dvd_sub hdvdN hdvdMain
  have hremEven : Even (N % (2 * m)) := even_iff_two_dvd.mpr hdvdRem
  obtain ⟨k, hk⟩ := hremEven
  have hkless : N % (2 * m) < 2 * m := Nat.mod_lt _ hm0
  refine ⟨N / (2 * m), k, Nat.div_pos hmN hm0, by omega, ?_⟩
  calc
    N = (2 * m) * (N / (2 * m)) + N % (2 * m) := hmod.symm
    _ = 2 * (N / (2 * m)) * m + 2 * k := by rw [hk]; ring

/-- The boxed quotient of a valid even decomposition is exactly `N/(2*m)`. -/
theorem even_box_decomposition_div {N m q k : ℕ} (hk : k < m) (hside : N = 2 * q * m + 2 * k) : N / (2 * m) = q := by
  apply Nat.div_eq_of_lt_le (k := q) (n := 2 * m)
  · rw [hside]
    have hcomm : q * (2 * m) = 2 * q * m := by ring
    omega
  · rw [hside]
    have hcomm : (q + 1) * (2 * m) = 2 * q * m + 2 * m := by ring
    omega

/-- Direct reflected-box lower bound at every sufficiently large even period.
The existential side equation is retained before dependent transport. -/
theorem exists_card_pow_le_zeroWinding_even (N m : ℕ) [NeZero N]
    (hN : Even N) (hm : 0 < m) (hmN : 2 * m ≤ N) :
    ∃ q k : ℕ, 0 < q ∧ k < m ∧ N = 2 * q * m + 2 * k ∧
      ((Fintype.card (BoxColoring m) : ℝ) / (3 * 2 ^ (4 * m))) ^ ((2 * q) ^ 2) ≤
        (Fintype.card (ZeroWindingEnvironment N) : ℝ) := by
  obtain ⟨q, k, hq, hk, hside⟩ := exists_even_box_decomposition N m hN hm hmN
  subst N
  exact ⟨q, k, hq, hk, rfl, card_pow_le_zeroWinding_of_largestBoundaryClass m q k hm hq⟩

/-- Quotient by a fixed positive integer, divided by a positive-valued side
sequence tending to infinity, converges to the reciprocal divisor. -/
theorem tendsto_natDiv_div_side (D : ℕ) (hD : 0 < D) (s : ℕ → ℕ)
    (hs : ∀ k, 0 < s k) (hsTop : Tendsto (fun k => (s k : ℝ)) atTop atTop) :
    Tendsto (fun k => ((s k / D : ℕ) : ℝ) / (s k : ℝ)) atTop (𝓝 (1 / (D : ℝ))) := by
  have hr : Tendsto (fun k => ((s k % D : ℕ) : ℝ) / (s k : ℝ)) atTop (𝓝 0) := by
    exact squeeze_zero (g := fun k => (D : ℝ) / (s k : ℝ))
      (fun k => by positivity) (fun k => by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.le_of_lt (Nat.mod_lt (s k) hD))
      (tendsto_const_nhds.div_atTop hsTop)
  have ht : Tendsto
      (fun k => (1 - ((s k % D : ℕ) : ℝ) / (s k : ℝ)) / (D : ℝ))
      atTop (𝓝 (1 / (D : ℝ))) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (hone.sub hr).div_const (D : ℝ)
  refine ht.congr' (Filter.Eventually.of_forall fun k => ?_)
  have hdecomp : (D : ℝ) * (s k / D : ℕ) + (s k % D : ℕ) = (s k : ℝ) := by
    exact_mod_cast Nat.div_add_mod (s k) D
  have hk : (s k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hs k))
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  symm
  field_simp
  nlinarith [hdecomp]

/-- The positive even side sequence tends to infinity in the reals. -/
theorem tendsto_evenTorusSide_atTop :
    Tendsto (fun k => (evenTorusSide k : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun k : ℕ => ?_) tendsto_boxSide_atTop
  unfold evenTorusSide
  push_cast
  linarith

/-- Logarithm of the denominator-corrected largest-boundary-class base. -/
def boundaryLogBase (m : ℕ) : ℝ :=
  boxLogCount m - (Real.log 3 + 4 * (m : ℝ) * Real.log 2)

/-- Fixed-`m` limiting entropy rate of the reflected-box lower bound. -/
def boundaryEntropyRate (m : ℕ) : ℝ := boundaryLogBase m / (m : ℝ) ^ 2

/-- Both-zero finite torus log cardinality per site. -/
def zeroWindingLogRatio (k : ℕ) : ℝ :=
  Real.log (Fintype.card (ZeroWindingEnvironment (evenTorusSide k))) /
    (evenTorusSide k : ℝ) ^ 2

/-- Balanced finite torus log cardinality per site. -/
def balancedLogRatio (k : ℕ) : ℝ :=
  Real.log (Fintype.card (BalancedEnvironment (evenTorusSide k))) /
    (evenTorusSide k : ℝ) ^ 2

/-- Raw finite torus log cardinality per site. -/
def iceLogRatio (k : ℕ) : ℝ :=
  Real.log (Fintype.card (IceEnvironment (evenTorusSide k))) /
    (evenTorusSide k : ℝ) ^ 2

/-- Common upper comparator for all three sequences. -/
def iceUpperComparator (k : ℕ) : ℝ :=
  boxEntropyRatio (2 * k + 1) +
    (2 * Real.log 2) / (evenTorusSide k : ℝ) -
      Real.log 3 / (evenTorusSide k : ℝ) ^ 2

/-- Lower comparator at fixed reflected-box side `m`. -/
def zeroWindingLowerComparator (k m : ℕ) : ℝ :=
  (2 * (((evenTorusSide k / (2 * m) : ℕ) : ℝ) / (evenTorusSide k : ℝ))) ^ 2 *
    boundaryLogBase m

/-- The raw cardinality estimate in logarithmic form. -/
theorem iceLogRatio_le_upperComparator (k : ℕ) :
    iceLogRatio k ≤ iceUpperComparator k := by
  let N := evenTorusSide k
  have hcard := three_mul_card_ice_le_two_pow_mul_boxColoring_of_neZero N
  have hpos : (0 : ℝ) < 3 * (Fintype.card (IceEnvironment N) : ℝ) := by positivity
  have hcardReal : 3 * (Fintype.card (IceEnvironment N) : ℝ) ≤
      (2 : ℝ) ^ (2 * N) * (Fintype.card (BoxColoring (N - 1)) : ℝ) := by
    exact_mod_cast hcard
  have hlog := Real.log_le_log hpos hcardReal
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hlog
  push_cast at hlog
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast evenTorusSide_pos k
  change Real.log 3 + Real.log (Fintype.card (IceEnvironment N)) ≤
    (2 * (N : ℝ)) * Real.log 2 + Real.log (Fintype.card (BoxColoring (N - 1))) at hlog
  calc
    iceLogRatio k = Real.log (Fintype.card (IceEnvironment N)) / (N : ℝ) ^ 2 := rfl
    _ ≤ (Real.log (Fintype.card (BoxColoring (N - 1))) +
        (2 * (N : ℝ)) * Real.log 2 - Real.log 3) / (N : ℝ) ^ 2 := by
      apply (div_le_div_iff_of_pos_right (by positivity)).2
      linarith
    _ = iceUpperComparator k := by
      have hN1 : N - 1 = 2 * k + 1 := by
        dsimp only [N, evenTorusSide]
        omega
      have hNR : (((2 * k + 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by
        dsimp only [N, evenTorusSide]
        push_cast
        ring
      have hRatio : boxEntropyRatio (2 * k + 1) =
          Real.log (Fintype.card (BoxColoring (N - 1))) / (N : ℝ) ^ 2 := by
        simp only [boxEntropyRatio, boxLogCount, hN1, hNR]
      unfold iceUpperComparator
      rw [hRatio]
      dsimp only [N, evenTorusSide]
      field_simp

/-- Upper comparators have the intrinsic box entropy as limit. -/
theorem tendsto_iceUpperComparator :
    Tendsto iceUpperComparator atTop (𝓝 boxTopologicalEntropy) := by
  have hseq : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
    exact tendsto_atTop_mono (fun k => by change k ≤ 2 * k + 1; omega) tendsto_id
  have hbox : Tendsto (fun k => boxEntropyRatio (2 * k + 1)) atTop
      (𝓝 boxTopologicalEntropy) := tendsto_boxEntropyRatio.comp hseq
  have hside := tendsto_evenTorusSide_atTop
  have htwo : Tendsto (fun k => (2 * Real.log 2) / (evenTorusSide k : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hside
  have hsideSq : Tendsto (fun k => (evenTorusSide k : ℝ) ^ 2) atTop atTop := by
    apply tendsto_atTop_mono (fun k => ?_) hside
    have hk : (1 : ℝ) ≤ (evenTorusSide k : ℝ) := by exact_mod_cast evenTorusSide_pos k
    nlinarith [sq_nonneg ((evenTorusSide k : ℝ) - 1)]
  have hthree : Tendsto (fun k => Real.log 3 / (evenTorusSide k : ℝ) ^ 2)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsideSq
  have h := (hbox.add htwo).sub hthree
  unfold iceUpperComparator
  simpa only [add_zero, sub_zero] using h


/-- Logarithm of the lower largest-boundary-class estimate at a valid size. -/
theorem zeroWindingLowerComparator_le (k m : ℕ) (hm : 0 < m) (hk : m ≤ k + 1) :
    zeroWindingLowerComparator k m ≤ zeroWindingLogRatio k := by
  let N := evenTorusSide k
  have hN : Even N := by
    dsimp only [N, evenTorusSide]
    exact ⟨k + 1, by ring⟩
  have hmN : 2 * m ≤ N := by
    dsimp only [N, evenTorusSide]
    omega
  obtain ⟨q, r, hq, hkr, hside, hcard⟩ :=
    exists_card_pow_le_zeroWinding_even N m hN hm hmN
  have hdiv : N / (2 * m) = q := even_box_decomposition_div hkr hside
  have hCpos : (0 : ℝ) < (Fintype.card (BoxColoring m) : ℝ) := by
    exact_mod_cast card_boxColoring_pos m
  have hCne : (Fintype.card (BoxColoring m) : ℝ) ≠ 0 := ne_of_gt hCpos
  have hbasePos : (0 : ℝ) < (Fintype.card (BoxColoring m) : ℝ) /
      (3 * 2 ^ (4 * m)) := div_pos hCpos (by positivity)
  have hpowPos : (0 : ℝ) < ((Fintype.card (BoxColoring m) : ℝ) /
      (3 * 2 ^ (4 * m))) ^ ((2 * q) ^ 2) := pow_pos hbasePos _
  have hlog := Real.log_le_log hpowPos hcard
  have hbaseLog : Real.log ((Fintype.card (BoxColoring m) : ℝ) /
      (3 * 2 ^ (4 * m))) = boundaryLogBase m := by
    rw [Real.log_div hCne (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    unfold boundaryLogBase boxLogCount
    push_cast
    ring
  rw [Real.log_pow, hbaseLog] at hlog
  push_cast at hlog
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast evenTorusSide_pos k
  change (2 * (((N / (2 * m) : ℕ) : ℝ) / (N : ℝ))) ^ 2 * boundaryLogBase m ≤
    Real.log (Fintype.card (ZeroWindingEnvironment N)) / (N : ℝ) ^ 2
  rw [hdiv]
  calc
    (2 * ((q : ℝ) / (N : ℝ))) ^ 2 * boundaryLogBase m =
        ((2 * (q : ℝ)) ^ 2 * boundaryLogBase m) / (N : ℝ) ^ 2 := by
      field_simp
    _ ≤ Real.log (Fintype.card (ZeroWindingEnvironment N)) / (N : ℝ) ^ 2 := by
      apply (div_le_div_iff_of_pos_right (by positivity)).2
      exact hlog

/-- The fixed-box lower comparator tends to its named boundary rate. -/
theorem tendsto_zeroWindingLowerComparator (m : ℕ) (hm : 0 < m) :
    Tendsto (fun k => zeroWindingLowerComparator k m) atTop
      (𝓝 (boundaryEntropyRate m)) := by
  have hq := tendsto_natDiv_div_side (2 * m) (Nat.mul_pos (by decide) hm)
    evenTorusSide evenTorusSide_pos tendsto_evenTorusSide_atTop
  have htwoConst : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hmain := ((htwoConst.mul hq).pow 2).mul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => boundaryLogBase m) atTop
      (𝓝 (boundaryLogBase m)))
  change Tendsto (fun k => zeroWindingLowerComparator k m) atTop _
  convert hmain using 1
  · rfl
  · unfold boundaryEntropyRate
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    field_simp
    congr 1
    push_cast
    ring

/-- Algebraic form separating the box entropy, the side correction, and the
perimeter correction of the lower rate. -/
theorem boundaryEntropyRate_eq (m : ℕ) (hm : 0 < m) :
    boundaryEntropyRate m =
      boxEntropyRatio m * (((m : ℝ) + 1) / (m : ℝ)) ^ 2 -
        (Real.log 3 / (m : ℝ) ^ 2 + (4 * Real.log 2) / (m : ℝ)) := by
  unfold boundaryEntropyRate boundaryLogBase boxEntropyRatio boxLogCount
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The side ratio `(m+1)/m` converges to one. -/
theorem tendsto_boxSideRatio_one :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
  have hr : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h : Tendsto (fun m : ℕ => 1 + (1 : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    simpa using hone.add hr
  refine h.congr' ((eventually_gt_atTop 0).mono fun m hm => ?_)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp

/-- After the boundary correction disappears, the fixed-box lower rates recover
exactly the intrinsic proper-colouring entropy. -/
theorem tendsto_boundaryEntropyRate :
    Tendsto boundaryEntropyRate atTop (𝓝 boxTopologicalEntropy) := by
  have hfac := tendsto_boxSideRatio_one
  have hsq : Tendsto (fun m : ℕ => (m : ℝ) ^ 2) atTop atTop := by
    apply tendsto_atTop_mono (fun m : ℕ => ?_) tendsto_natCast_atTop_atTop
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith [sq_nonneg ((m : ℝ) - 1)]
  have hthree : Tendsto (fun m : ℕ => Real.log 3 / (m : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hfour : Tendsto (fun m : ℕ => (4 * Real.log 2) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (tendsto_boxEntropyRatio.mul (hfac.pow 2)).sub (hthree.add hfour)
  have hlim : Tendsto
      (fun m => boxEntropyRatio m * (((m : ℝ) + 1) / (m : ℝ)) ^ 2 -
        (Real.log 3 / (m : ℝ) ^ 2 + (4 * Real.log 2) / (m : ℝ)))
      atTop (𝓝 boxTopologicalEntropy) := by
    simpa using h
  exact hlim.congr' ((eventually_gt_atTop 0).mono fun m hm =>
    (boundaryEntropyRate_eq m hm).symm)


@[simp] theorem card_zeroWinding_even_pos (k : ℕ) :
    0 < Fintype.card (ZeroWindingEnvironment (evenTorusSide k)) := by
  have hz : Nonempty (ZeroWindingEnvironment (evenTorusSide k)) := by
    unfold evenTorusSide
    exact zeroWindingEnvironment_nonempty k
  exact @Fintype.card_pos _ _ hz

/-- Both-zero log cardinality is at most balanced log cardinality. -/
theorem zeroWindingLog_le_balancedLog (k : ℕ) :
    Real.log (Fintype.card (ZeroWindingEnvironment (evenTorusSide k))) ≤
      Real.log (Fintype.card (BalancedEnvironment (evenTorusSide k))) := by
  apply Real.log_le_log (by exact_mod_cast card_zeroWinding_even_pos k)
  exact_mod_cast card_zeroWinding_le_balanced (evenTorusSide k)

/-- Balanced log cardinality is at most raw log cardinality. -/
theorem balancedLog_le_iceLog (k : ℕ) :
    Real.log (Fintype.card (BalancedEnvironment (evenTorusSide k))) ≤
      Real.log (Fintype.card (IceEnvironment (evenTorusSide k))) := by
  have hposNat : 0 < Fintype.card (BalancedEnvironment (evenTorusSide k)) :=
    (card_zeroWinding_even_pos k).trans_le (card_zeroWinding_le_balanced _)
  apply Real.log_le_log (by exact_mod_cast hposNat)
  exact_mod_cast card_balanced_le_ice (evenTorusSide k)

@[simp] theorem zeroWindingLogRatio_le_balancedLogRatio (k : ℕ) :
    zeroWindingLogRatio k ≤ balancedLogRatio k := by
  exact div_le_div_of_nonneg_right (zeroWindingLog_le_balancedLog k) (sq_nonneg _)

@[simp] theorem balancedLogRatio_le_iceLogRatio (k : ℕ) :
    balancedLogRatio k ≤ iceLogRatio k := by
  exact div_le_div_of_nonneg_right (balancedLog_le_iceLog k) (sq_nonneg _)

@[simp] theorem zeroWindingLogRatio_le_iceLogRatio (k : ℕ) :
    zeroWindingLogRatio k ≤ iceLogRatio k :=
  (zeroWindingLogRatio_le_balancedLogRatio k).trans (balancedLogRatio_le_iceLogRatio k)

/-- The both-zero finite-torus count has the proper-colouring entropy limit. -/
theorem tendsto_zeroWindingLogRatio :
    Tendsto zeroWindingLogRatio atTop (𝓝 boxTopologicalEntropy) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro L hL
    have hm := ((tendsto_boundaryEntropyRate.eventually (lt_mem_nhds hL)).and
      (eventually_gt_atTop 0)).exists
    obtain ⟨m, hmL, hmpos⟩ := hm
    have hc := (tendsto_zeroWindingLowerComparator m hmpos).eventually (lt_mem_nhds hmL)
    filter_upwards [hc, eventually_ge_atTop m] with k hkcomp hkm
    exact hkcomp.trans_le (zeroWindingLowerComparator_le k m hmpos (by omega))
  · intro L hL
    have hu := tendsto_iceUpperComparator.eventually (gt_mem_nhds hL)
    filter_upwards [hu] with k hk
    exact (zeroWindingLogRatio_le_iceLogRatio k).trans_lt
      ((iceLogRatio_le_upperComparator k).trans_lt hk)

/-- The raw finite-torus count has the same proper-colouring entropy limit. -/
theorem tendsto_iceLogRatio : Tendsto iceLogRatio atTop (𝓝 boxTopologicalEntropy) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro L hL
    have hz := tendsto_zeroWindingLogRatio.eventually (lt_mem_nhds hL)
    filter_upwards [hz] with k hk
    exact hk.trans_le (zeroWindingLogRatio_le_iceLogRatio k)
  · intro L hL
    have hu := tendsto_iceUpperComparator.eventually (gt_mem_nhds hL)
    filter_upwards [hu] with k hk
    exact (iceLogRatio_le_upperComparator k).trans_lt hk

/-- The balanced finite-torus count has the same entropy limit, by the actual
finite both-zero/balanced/raw sandwich rather than any sector probability. -/
theorem tendsto_balancedLogRatio :
    Tendsto balancedLogRatio atTop (𝓝 boxTopologicalEntropy) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_zeroWindingLogRatio
    tendsto_iceLogRatio zeroWindingLogRatio_le_balancedLogRatio
    balancedLogRatio_le_iceLogRatio

/-- All three actual positive-even finite-torus normalized log cardinalities
have one common, proved proper-colouring entropy limit. -/
theorem tendsto_evenTorusLogCounts :
    Tendsto zeroWindingLogRatio atTop (𝓝 boxTopologicalEntropy) ∧
      Tendsto balancedLogRatio atTop (𝓝 boxTopologicalEntropy) ∧
        Tendsto iceLogRatio atTop (𝓝 boxTopologicalEntropy) :=
  ⟨tendsto_zeroWindingLogRatio, tendsto_balancedLogRatio, tendsto_iceLogRatio⟩

end

end SquareIce.TorusLimit.Entropy
