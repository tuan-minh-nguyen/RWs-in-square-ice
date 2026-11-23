import SquareIce.Analysis.BesselNormalization
import SquareIce.Analysis.HeatMultiplier

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce.MassiveHeat
noncomputable section

/-- Reindexing between Bessel-series indices `(j,k)` and two Poisson indices. -/
def skellamEquiv : ℕ × ℤ ≃ ℕ × ℕ where
  toFun q := (q.1 + q.2.toNat, q.1 + (-q.2).toNat)
  invFun q := (min q.1 q.2, (q.1 : ℤ) - (q.2 : ℤ))
  left_inv q := by
    rcases q with ⟨j, k⟩
    cases k with
    | ofNat n => simp
    | negSucc n => simp <;> omega
  right_inv q := by
    rcases q with ⟨R, L⟩
    simp only
    by_cases h : R ≤ L
    · have hZ : (R : ℤ) - (L : ℤ) ≤ 0 := by omega
      simp [min_eq_left h, Int.toNat_of_nonpos hZ] <;> omega
    · have hZ : 0 ≤ (R : ℤ) - (L : ℤ) := by omega
      simp [min_eq_right (Nat.le_of_not_ge h), Int.toNat_of_nonneg hZ] <;> omega

/-- One summand of `I_n(2s)`, in the paper's normalization. -/
def modifiedBesselTerm (s : ℝ) (j n : ℕ) : ℝ :=
  s ^ (2 * j + n) / (j.factorial : ℝ) / ((j + n).factorial : ℝ)

/-- The integer-order modified Bessel function at `2s`, defined directly by
its absolutely convergent series (summability is proved below for `s ≥ 0`). -/
def modifiedBessel (s : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, modifiedBesselTerm s j n

/-- The one-dimensional heat kernel in `lem:mult`:
`p_s(k) = exp (-2s) I_|k|(2s)`. -/
def oneDimHeatKernel (s : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-2 * s) * modifiedBessel s k.natAbs

lemma modifiedBesselTerm_mul_zpow_transport {s r : ℝ} (hr : r ≠ 0)
    (j : ℕ) (k : ℤ) :
    modifiedBesselTerm s j k.natAbs * r ^ k =
      let q := skellamEquiv (j, k)
      ((s * r) ^ q.1 / (q.1.factorial : ℝ)) *
        ((s / r) ^ q.2 / (q.2.factorial : ℝ)) := by
  cases k with
  | ofNat n =>
      simp [modifiedBesselTerm, skellamEquiv, zpow_natCast, pow_add, mul_pow,
        div_pow]
      field_simp
      ring
  | negSucc n =>
      simp [modifiedBesselTerm, skellamEquiv, zpow_neg, zpow_natCast, pow_add,
        mul_pow, div_pow, hr]
      field_simp
      ring

/-- Product of the Poisson weights with parameters `s*r` and `s/r`. -/
def poissonPairTerm (s r : ℝ) (q : ℕ × ℕ) : ℝ :=
  ((s * r) ^ q.1 / (q.1.factorial : ℝ)) *
    ((s / r) ^ q.2 / (q.2.factorial : ℝ))

lemma poissonPairTerm_nonneg {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (q : ℕ × ℕ) : 0 ≤ poissonPairTerm s r q := by
  unfold poissonPairTerm
  exact mul_nonneg
    (div_nonneg (pow_nonneg (mul_nonneg hs hr) _) (by positivity))
    (div_nonneg (pow_nonneg (div_nonneg hs hr) _) (by positivity))

lemma summable_poissonPairTerm {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    Summable (poissonPairTerm s r) := by
  have hR := Real.summable_pow_div_factorial (s * r)
  have hL := Real.summable_pow_div_factorial (s / r)
  have hRn : Summable (fun n : ℕ => ‖(s * r) ^ n / (n.factorial : ℝ)‖) := by
    apply hR.congr
    intro n
    symm
    apply Real.norm_of_nonneg
    exact div_nonneg (pow_nonneg (mul_nonneg hs hr.le) _) (by positivity)
  have hLn : Summable (fun n : ℕ => ‖(s / r) ^ n / (n.factorial : ℝ)‖) := by
    apply hL.congr
    intro n
    symm
    apply Real.norm_of_nonneg
    exact div_nonneg (pow_nonneg (div_nonneg hs hr.le) _) (by positivity)
  exact summable_mul_of_summable_norm hRn hLn

lemma tsum_poissonPairTerm {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    (∑' q : ℕ × ℕ, poissonPairTerm s r q) = Real.exp (s * r + s / r) := by
  calc
    (∑' q : ℕ × ℕ, poissonPairTerm s r q) =
        (∑' R : ℕ, (s * r) ^ R / (R.factorial : ℝ)) *
          ∑' L : ℕ, (s / r) ^ L / (L.factorial : ℝ) := by
      have hR := Real.summable_pow_div_factorial (s * r)
      have hL := Real.summable_pow_div_factorial (s / r)
      have hRn : Summable (fun n : ℕ => ‖(s * r) ^ n / (n.factorial : ℝ)‖) := by
        apply hR.congr
        intro n
        symm
        apply Real.norm_of_nonneg
        exact div_nonneg (pow_nonneg (mul_nonneg hs hr.le) _) (by positivity)
      have hLn : Summable (fun n : ℕ => ‖(s / r) ^ n / (n.factorial : ℝ)‖) := by
        apply hL.congr
        intro n
        symm
        apply Real.norm_of_nonneg
        exact div_nonneg (pow_nonneg (div_nonneg hs hr.le) _) (by positivity)
      exact (tsum_mul_tsum_of_summable_norm hRn hLn).symm
    _ = Real.exp (s * r) * Real.exp (s / r) := by
      rw [Real.exp_eq_exp_ℝ]
      exact congrArg₂ (· * ·)
        (NormedSpace.expSeries_div_hasSum_exp (s * r)).tsum_eq
        (NormedSpace.expSeries_div_hasSum_exp (s / r)).tsum_eq
    _ = Real.exp (s * r + s / r) := (Real.exp_add _ _).symm

/-- Reindex `ℤ × ℕ` directly to two Poisson indices. -/
def poissonIndexEquiv : ℤ × ℕ ≃ ℕ × ℕ :=
  (Equiv.prodComm ℤ ℕ).trans skellamEquiv

/-- The generating-series summands before applying `poissonIndexEquiv`. -/
def weightedBesselDouble (s r : ℝ) (q : ℤ × ℕ) : ℝ :=
  modifiedBesselTerm s q.2 q.1.natAbs * r ^ q.1

lemma weightedBesselDouble_eq_poissonPairTerm {s r : ℝ} (hr : r ≠ 0)
    (q : ℤ × ℕ) :
    weightedBesselDouble s r q = poissonPairTerm s r (poissonIndexEquiv q) := by
  rcases q with ⟨k, j⟩
  exact modifiedBesselTerm_mul_zpow_transport hr j k

lemma summable_weightedBesselDouble {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    Summable (weightedBesselDouble s r) := by
  have hpair := summable_poissonPairTerm hs hr
  have hcomp : Summable (fun q : ℤ × ℕ => poissonPairTerm s r (poissonIndexEquiv q)) :=
    (poissonIndexEquiv.summable_iff (f := poissonPairTerm s r)).mpr hpair
  exact hcomp.congr (fun q => (weightedBesselDouble_eq_poissonPairTerm hr.ne' q).symm)

lemma tsum_weightedBesselDouble {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    (∑' q : ℤ × ℕ, weightedBesselDouble s r q) = Real.exp (s * r + s / r) := by
  calc
    (∑' q : ℤ × ℕ, weightedBesselDouble s r q) =
        ∑' q : ℤ × ℕ, poissonPairTerm s r (poissonIndexEquiv q) :=
      tsum_congr (weightedBesselDouble_eq_poissonPairTerm hr.ne')
    _ = ∑' q : ℕ × ℕ, poissonPairTerm s r q :=
      poissonIndexEquiv.tsum_eq (poissonPairTerm s r)
    _ = Real.exp (s * r + s / r) := tsum_poissonPairTerm hs hr

lemma oneDimHeatKernel_mul_zpow_eq_tsum (s r : ℝ) (k : ℤ) :
    oneDimHeatKernel s k * r ^ k =
      Real.exp (-2 * s) * ∑' j : ℕ, weightedBesselDouble s r (k, j) := by
  simp only [oneDimHeatKernel, modifiedBessel, mul_assoc, ← tsum_mul_right]
  rfl

lemma summable_oneDimHeatKernel_mul_zpow {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    Summable (fun k : ℤ => oneDimHeatKernel s k * r ^ k) := by
  have hdouble := summable_weightedBesselDouble hs hr
  have houter : Summable (fun k : ℤ => ∑' j : ℕ, weightedBesselDouble s r (k, j)) :=
    hdouble.prod
  have hscaled := houter.mul_left (Real.exp (-2 * s))
  exact hscaled.congr (fun k => (oneDimHeatKernel_mul_zpow_eq_tsum s r k).symm)

/-- Exact Laurent characteristic function of the classical walk kernel.  The
left side converges absolutely under the same hypotheses. -/
theorem tsum_oneDimHeatKernel_mul_zpow {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    (∑' k : ℤ, oneDimHeatKernel s k * r ^ k) =
      Real.exp (s * (r + r⁻¹ - 2)) := by
  have hdouble := summable_weightedBesselDouble hs hr
  calc
    (∑' k : ℤ, oneDimHeatKernel s k * r ^ k) =
        ∑' k : ℤ, Real.exp (-2 * s) * ∑' j : ℕ, weightedBesselDouble s r (k, j) :=
      tsum_congr (oneDimHeatKernel_mul_zpow_eq_tsum s r)
    _ = Real.exp (-2 * s) * ∑' k : ℤ, ∑' j : ℕ, weightedBesselDouble s r (k, j) :=
      tsum_mul_left
    _ = Real.exp (-2 * s) * ∑' q : ℤ × ℕ, weightedBesselDouble s r q := by
      rw [hdouble.tsum_prod]
    _ = Real.exp (-2 * s) * Real.exp (s * r + s / r) := by
      rw [tsum_weightedBesselDouble hs hr]
    _ = Real.exp (s * (r + r⁻¹ - 2)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hr.ne']
      ring

lemma summable_oneDimHeatKernel {s : ℝ} (hs : 0 ≤ s) :
    Summable (oneDimHeatKernel s) := by
  simpa using summable_oneDimHeatKernel_mul_zpow hs (zero_lt_one)

/-- The Skellam/Bessel kernel is a probability mass function. -/
theorem tsum_oneDimHeatKernel {s : ℝ} (hs : 0 ≤ s) :
    (∑' k : ℤ, oneDimHeatKernel s k) = 1 := by
  simpa [show (1 : ℝ) + 1 - 2 = 0 by ring] using
    tsum_oneDimHeatKernel_mul_zpow hs (zero_lt_one)

lemma modifiedBesselTerm_nonneg {s : ℝ} (hs : 0 ≤ s) (j n : ℕ) :
    0 ≤ modifiedBesselTerm s j n := by
  exact div_nonneg (div_nonneg (pow_nonneg hs _) (by positivity)) (by positivity)

lemma summable_modifiedBesselTerm {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    Summable (fun j : ℕ => modifiedBesselTerm s j n) := by
  have h := (summable_weightedBesselDouble hs (zero_lt_one)).prod_factor (n : ℤ)
  simpa [weightedBesselDouble] using h

lemma modifiedBessel_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ modifiedBessel s n := by
  exact tsum_nonneg (modifiedBesselTerm_nonneg hs · n)

lemma oneDimHeatKernel_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    0 ≤ oneDimHeatKernel s k := by
  exact mul_nonneg (Real.exp_nonneg _) (modifiedBessel_nonneg hs _)

lemma oneDimHeatKernel_neg (s : ℝ) (k : ℤ) :
    oneDimHeatKernel s (-k) = oneDimHeatKernel s k := by
  simp [oneDimHeatKernel]

/-- Discrete convolution of product kernels factors exactly into the product
of the two coordinate convolutions.  This is an algebraic identity for general
summable real kernels; no mass or sign assumption is needed. -/
theorem discreteConv_productKernel {f g u v : ℤ → ℝ}
    (hf : Summable f) (hg : Summable g) (hu : Summable u) (hv : Summable v)
    (z : ℤ × ℤ) :
    discreteConv (fun y : ℤ × ℤ => f y.1 * u y.2)
        (fun y : ℤ × ℤ => g y.1 * v y.2) z =
      discreteConv f g z.1 * discreteConv u v z.2 := by
  have hf' : Summable (fun x : ℤ => ‖f x * g (z.1 - x)‖) := by
    simpa only [Real.norm_eq_abs] using summable_discreteConv_abs_terms hf hg z.1
  have hu' : Summable (fun y : ℤ => ‖u y * v (z.2 - y)‖) := by
    simpa only [Real.norm_eq_abs] using summable_discreteConv_abs_terms hu hv z.2
  unfold discreteConv
  rw [tsum_mul_tsum_of_summable_norm hf' hu']
  apply tsum_congr
  rintro ⟨x, y⟩
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

/-- Convolution respects products of summable kernels. -/
theorem productKernel_eq_discreteConv {f g h : ℤ → ℝ}
    (hsemi : h = discreteConv f g) (hf : Summable f) (hg : Summable g) :
    productKernel h = discreteConv (productKernel f) (productKernel g) := by
  funext z
  rw [hsemi]
  exact (discreteConv_productKernel hf hg hf hg z).symm

/-- The exact `hP` interface for the actual walk, reduced only to its
one-dimensional half-time semigroup identity. -/
theorem productHeat_eq_discreteConv_square {s : ℝ} (hs : 0 ≤ s)
    (hsemi : oneDimHeatKernel s =
      discreteConv (oneDimHeatKernel (s / 2)) (oneDimHeatKernel (s / 2))) :
    productKernel (oneDimHeatKernel s) =
      discreteConv (productKernel (oneDimHeatKernel (s / 2)))
        (productKernel (oneDimHeatKernel (s / 2))) := by
  exact productKernel_eq_discreteConv hsemi
    (summable_oneDimHeatKernel (by positivity : 0 ≤ s / 2))
    (summable_oneDimHeatKernel (by positivity : 0 ≤ s / 2))

/-- A generating-series summand of the actual two-dimensional product walk. -/
def twoDimHeatGeneratingTerm (s r₁ r₂ : ℝ) (z : ℤ × ℤ) : ℝ :=
  productKernel (oneDimHeatKernel s) z * r₁ ^ z.1 * r₂ ^ z.2

lemma summable_oneDimHeatGenerating_norm {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    Summable (fun k : ℤ => ‖oneDimHeatKernel s k * r ^ k‖) := by
  have h := summable_oneDimHeatKernel_mul_zpow hs hr
  apply h.congr
  intro k
  symm
  apply Real.norm_of_nonneg
  exact mul_nonneg (oneDimHeatKernel_nonneg hs k) (zpow_nonneg hr.le _)

lemma summable_twoDimHeatGeneratingTerm {s r₁ r₂ : ℝ}
    (hs : 0 ≤ s) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Summable (twoDimHeatGeneratingTerm s r₁ r₂) := by
  have h₁ := summable_oneDimHeatGenerating_norm hs hr₁
  have h₂ := summable_oneDimHeatGenerating_norm hs hr₂
  have hprod := summable_mul_of_summable_norm h₁ h₂
  apply hprod.congr
  rintro ⟨k, l⟩
  simp [twoDimHeatGeneratingTerm, productKernel, Real.norm_eq_abs,
    abs_of_nonneg (oneDimHeatKernel_nonneg hs _), abs_of_nonneg (zpow_nonneg hr₁.le _),
    abs_of_nonneg (zpow_nonneg hr₂.le _)]
  ring

/-- Exact joint Laurent characteristic of the two independent classical walk
coordinates.  The series is summable by the preceding theorem. -/
theorem tsum_twoDimHeatGeneratingTerm {s r₁ r₂ : ℝ}
    (hs : 0 ≤ s) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (∑' z : ℤ × ℤ, twoDimHeatGeneratingTerm s r₁ r₂ z) =
      Real.exp (s * (r₁ + r₁⁻¹ + r₂ + r₂⁻¹ - 4)) := by
  have h₁ := summable_oneDimHeatGenerating_norm hs hr₁
  have h₂ := summable_oneDimHeatGenerating_norm hs hr₂
  calc
    (∑' z : ℤ × ℤ, twoDimHeatGeneratingTerm s r₁ r₂ z) =
        ∑' z : ℤ × ℤ,
          (oneDimHeatKernel s z.1 * r₁ ^ z.1) *
            (oneDimHeatKernel s z.2 * r₂ ^ z.2) := by
      apply tsum_congr
      rintro ⟨k, l⟩
      simp only [twoDimHeatGeneratingTerm, productKernel]
      ring
    _ = (∑' k : ℤ, oneDimHeatKernel s k * r₁ ^ k) *
          ∑' l : ℤ, oneDimHeatKernel s l * r₂ ^ l :=
      (tsum_mul_tsum_of_summable_norm h₁ h₂).symm
    _ = Real.exp (s * (r₁ + r₁⁻¹ - 2)) * Real.exp (s * (r₂ + r₂⁻¹ - 2)) := by
      rw [tsum_oneDimHeatKernel_mul_zpow hs hr₁,
        tsum_oneDimHeatKernel_mul_zpow hs hr₂]
    _ = Real.exp (s * (r₁ + r₁⁻¹ + r₂ + r₂⁻¹ - 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring

lemma summable_twoDimHeatKernel {s : ℝ} (hs : 0 ≤ s) :
    Summable (productKernel (oneDimHeatKernel s)) := by
  apply (summable_twoDimHeatGeneratingTerm hs (zero_lt_one) (zero_lt_one)).congr
  rintro ⟨k, l⟩
  simp [twoDimHeatGeneratingTerm]

/-- Total mass one of the actual two-dimensional product walk. -/
theorem tsum_twoDimHeatKernel {s : ℝ} (hs : 0 ≤ s) :
    (∑' z : ℤ × ℤ, productKernel (oneDimHeatKernel s) z) = 1 := by
  have h := tsum_twoDimHeatGeneratingTerm hs (zero_lt_one) (zero_lt_one)
  simpa [twoDimHeatGeneratingTerm, show (1 : ℝ) + 1 + 1 + 1 - 4 = 0 by ring] using h


/-- Compare the Skellam presentation with the canonical factorial-series
normalization used by the order and mass modules. -/
theorem modifiedBessel_eq_I (s : ℝ) (n : ℕ) :
    modifiedBessel s n = modifiedBesselI n (2 * s) := by
  unfold modifiedBessel modifiedBesselI modifiedBesselTerm besselSeriesTerm
  simp only [div_div, show 2 * s / 2 = s by ring]

/-- All Skellam-characteristic results can consequently be used for the same
classical walk as the order and exact-mass results. -/
theorem oneDimHeatKernel_eq_classicalWalkKernel (s : ℝ) (k : ℤ) :
    oneDimHeatKernel s k = classicalWalkKernel s k := by
  rw [oneDimHeatKernel, modifiedBessel_eq_I]
  rfl

#print axioms oneDimHeatKernel_eq_classicalWalkKernel

end
end SquareIce.MassiveHeat
