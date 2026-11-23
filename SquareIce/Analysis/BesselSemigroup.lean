import SquareIce.Analysis.BesselNormalization
import SquareIce.Analysis.HeatMultiplierAdapter

/-!
# Semigroup law of the classical Skellam heat kernel

The proof is entirely at the level of the factorial series.  A pair of
natural numbers represents the two Poisson variables in the Laurent series;
taking their difference gives the integer Bessel coefficient.  Convolution
of these coefficients is computed by two different fiberings of the product
on `(ℕ × ℕ) × (ℕ × ℕ)`.  One fibering gives the integer convolution and the
other gives the Cauchy product of exponential series.  No Fourier inversion
or coefficient-extraction principle is assumed.
-/

open scoped BigOperators Topology
open Filter Set

namespace SquareIce.MassiveHeat

noncomputable section

/-- The integer represented by two Poisson indices. -/
def poissonDiff (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

/-- The two Poisson indices obtained by adding the corresponding indices of
two independent pairs. -/
def addPoissonPairs (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (x.1.1 + x.2.1, x.1.2 + x.2.2)

/-- The two integer differences of a product of two Poisson pairs. -/
def poissonDiffProd (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ × ℤ :=
  (poissonDiff x.1, poissonDiff x.2)

@[simp] lemma poissonDiff_addPoissonPairs
    (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    poissonDiff (addPoissonPairs x) = poissonDiff x.1 + poissonDiff x.2 := by
  simp only [poissonDiff, addPoissonPairs, Nat.cast_add]
  ring

/-- A fiber of a composite map is the disjoint sum of the fibers of the
outer map, each fibered again by the inner map. -/
def fiberCompEquiv {X Y Z : Type*} (f : X → Y) (g : Y → Z) (z : Z) :
    ((Σ y : g ⁻¹' {z}, f ⁻¹' {(y : Y)}) ≃ (g ∘ f) ⁻¹' {z}) where
  toFun q := ⟨q.2.1, by
    change g (f q.2.1) = z
    rw [q.2.property]
    exact q.1.property⟩
  invFun x := ⟨⟨f x.1, x.property⟩, ⟨x.1, rfl⟩⟩
  left_inv q := by
    rcases q with ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
    simp only [mem_preimage, mem_singleton_iff] at hx
    subst y
    rfl
  right_inv x := by rfl

/-- Tonelli's theorem for an absolutely summable family, expressed with
fibers rather than an iterated-product hypothesis. -/
lemma tsum_fiber_comp {X Y Z : Type*} {w : X → ℝ} (hw : Summable w)
    (f : X → Y) (g : Y → Z) (z : Z) :
    (∑' x : (g ∘ f) ⁻¹' {z}, w x.1) =
      ∑' y : g ⁻¹' {z}, ∑' x : f ⁻¹' {(y : Y)}, w x.1 := by
  let e := fiberCompEquiv f g z
  have hinj : Function.Injective
      (fun q : (Σ y : g ⁻¹' {z}, f ⁻¹' {(y : Y)}) => q.2.1) := by
    rintro ⟨⟨ya, hya⟩, ⟨xa, hxa⟩⟩ ⟨⟨yb, hyb⟩, ⟨xb, hxb⟩⟩ hab
    simp only [mem_preimage, mem_singleton_iff] at hxa hxb
    change xa = xb at hab
    subst xb
    have hy : ya = yb := hxa.symm.trans hxb
    cases hy
    rfl
  have hs : Summable
      (fun q : (Σ y : g ⁻¹' {z}, f ⁻¹' {(y : Y)}) => w q.2.1) :=
    hw.comp_injective hinj
  calc
    (∑' x : (g ∘ f) ⁻¹' {z}, w x.1) =
        ∑' q : (Σ y : g ⁻¹' {z}, f ⁻¹' {(y : Y)}), w q.2.1 := by
      exact (e.tsum_eq (fun x : (g ∘ f) ⁻¹' {z} => w x.1)).symm
    _ = ∑' y : g ⁻¹' {z}, ∑' x : f ⁻¹' {(y : Y)}, w x.1 :=
      hs.tsum_sigma

/-- The finite Cauchy coefficient of two exponential series. -/
lemma sum_antidiagonal_expTerm (a b : ℝ) (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      expTerm a p.1 * expTerm b p.2) = expTerm (a + b) n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => expTerm a i * expTerm b j) n]
  unfold expTerm
  rw [add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [Nat.cast_choose ℝ hkn]
  field_simp

/-- The product on two independent Poisson pairs. -/
def productPairTerm (a b : ℝ) (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  pairTerm a x.1 * pairTerm b x.2

lemma summable_productPairTerm (a b : ℝ) : Summable (productPairTerm a b) := by
  exact summable_mul_of_summable_norm
    (summable_pairTerm a).norm (summable_pairTerm b).norm

/-- A joint integer-difference fiber is a product of the two separate
integer-difference fibers. -/
def poissonDiffProdFiberEquiv (k l : ℤ) :
    poissonDiffProd ⁻¹' {(k, l)} ≃
      (poissonDiff ⁻¹' {k}) × (poissonDiff ⁻¹' {l}) where
  toFun x := (⟨x.1.1, congrArg Prod.fst x.property⟩,
    ⟨x.1.2, congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1.1, x.2.1), by
    apply Prod.ext
    · exact x.1.property
    · exact x.2.property⟩
  left_inv x := by rfl
  right_inv x := by rfl

/-- The parametrization of the integer addition antidiagonal by its first
coordinate; the second coordinate can be negative. -/
def integerAddFiberEquiv (n : ℤ) :
    ℤ ≃ (fun kl : ℤ × ℤ => kl.1 + kl.2) ⁻¹' {n} where
  toFun k := ⟨(k, n - k), by simp⟩
  invFun kl := kl.1.1
  left_inv k := rfl
  right_inv kl := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      have h := kl.property
      simp only [mem_preimage, mem_singleton_iff] at h
      omega

lemma tsum_productPairTerm_diffProd_fiber (a b : ℝ) (k l : ℤ) :
    (∑' x : poissonDiffProd ⁻¹' {(k, l)}, productPairTerm a b x.1) =
      besselSeries a k.natAbs * besselSeries b l.natAbs := by
  let e := poissonDiffProdFiberEquiv k l
  have ha : Summable (fun p : poissonDiff ⁻¹' {k} => ‖pairTerm a p.1‖) := by
    exact (summable_pairTerm a).norm.subtype _
  have hb : Summable (fun p : poissonDiff ⁻¹' {l} => ‖pairTerm b p.1‖) := by
    exact (summable_pairTerm b).norm.subtype _
  calc
    (∑' x : poissonDiffProd ⁻¹' {(k, l)}, productPairTerm a b x.1) =
        ∑' y : (poissonDiff ⁻¹' {k}) × (poissonDiff ⁻¹' {l}),
          pairTerm a y.1.1 * pairTerm b y.2.1 := by
      exact e.tsum_eq (fun y : (poissonDiff ⁻¹' {k}) × (poissonDiff ⁻¹' {l}) =>
        pairTerm a y.1.1 * pairTerm b y.2.1)
    _ = (∑' p : poissonDiff ⁻¹' {k}, pairTerm a p.1) *
          ∑' q : poissonDiff ⁻¹' {l}, pairTerm b q.1 :=
      (tsum_mul_tsum_of_summable_norm ha hb).symm
    _ = besselSeries a k.natAbs * besselSeries b l.natAbs := by
      congr 1
      · change (∑' p : ((fun p : ℕ × ℕ =>
          (p.1 : ℤ) - (p.2 : ℤ)) ⁻¹' {k}), pairTerm a p.1) = _
        exact tsum_diagonal a k
      · change (∑' p : ((fun p : ℕ × ℕ =>
          (p.1 : ℤ) - (p.2 : ℤ)) ⁻¹' {l}), pairTerm b p.1) = _
        exact tsum_diagonal b l

/-- The integer-difference fibering of the four Poisson indices computes the
ordinary signed integer convolution of the two Bessel coefficient sequences. -/
lemma tsum_productPairTerm_diff_fiber_eq_discreteConv (a b : ℝ) (n : ℤ) :
    (∑' x : (((fun kl : ℤ × ℤ => kl.1 + kl.2) ∘ poissonDiffProd) ⁻¹' {n}),
      productPairTerm a b x.1) =
      discreteConv (fun k : ℤ => besselSeries a k.natAbs)
        (fun k : ℤ => besselSeries b k.natAbs) n := by
  rw [tsum_fiber_comp (summable_productPairTerm a b)
    poissonDiffProd (fun kl : ℤ × ℤ => kl.1 + kl.2) n]
  have hinner (kl : ℤ × ℤ) :
      (∑' x : poissonDiffProd ⁻¹' {kl}, productPairTerm a b x.1) =
        besselSeries a kl.1.natAbs * besselSeries b kl.2.natAbs := by
    rcases kl with ⟨k, l⟩
    exact tsum_productPairTerm_diffProd_fiber a b k l
  simp only [hinner]
  exact ((integerAddFiberEquiv n).tsum_eq
    (fun kl : (fun kl : ℤ × ℤ => kl.1 + kl.2) ⁻¹' {n} =>
      besselSeries a kl.1.1.natAbs * besselSeries b kl.1.2.natAbs)).symm

/-- The fiber of the coordinatewise addition of two Poisson pairs is a
product of two finite natural-number antidiagonals. -/
def addPoissonPairsFiberEquiv (u v : ℕ) :
    addPoissonPairs ⁻¹' {(u, v)} ≃
      (Finset.HasAntidiagonal.antidiagonal u) ×
        (Finset.HasAntidiagonal.antidiagonal v) where
  toFun x :=
    (⟨(x.1.1.1, x.1.2.1), by
        apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
        exact congrArg Prod.fst x.property⟩,
      ⟨(x.1.1.2, x.1.2.2), by
        apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
        exact congrArg Prod.snd x.property⟩)
  invFun x :=
    ⟨((x.1.1.1, x.2.1.1), (x.1.1.2, x.2.1.2)), by
      apply Prod.ext
      · exact Finset.HasAntidiagonal.mem_antidiagonal.mp x.1.property
      · exact Finset.HasAntidiagonal.mem_antidiagonal.mp x.2.property⟩
  left_inv x := by rfl
  right_inv x := by rfl

/-- Coordinatewise addition of the Poisson indices gives the finite Cauchy
product separately in the two coordinates. -/
lemma tsum_productPairTerm_addPoissonPairs_fiber (a b : ℝ) (u v : ℕ) :
    (∑' x : addPoissonPairs ⁻¹' {(u, v)}, productPairTerm a b x.1) =
      pairTerm (a + b) (u, v) := by
  let e := addPoissonPairsFiberEquiv u v
  calc
    (∑' x : addPoissonPairs ⁻¹' {(u, v)}, productPairTerm a b x.1) =
        ∑' y : (Finset.HasAntidiagonal.antidiagonal u) ×
            (Finset.HasAntidiagonal.antidiagonal v),
          pairTerm a (y.1.1.1, y.2.1.1) *
            pairTerm b (y.1.1.2, y.2.1.2) := by
      exact e.tsum_eq (fun y : (Finset.HasAntidiagonal.antidiagonal u) ×
          (Finset.HasAntidiagonal.antidiagonal v) =>
        pairTerm a (y.1.1.1, y.2.1.1) * pairTerm b (y.1.1.2, y.2.1.2))
    _ = (∑' p : (Finset.HasAntidiagonal.antidiagonal u),
            expTerm a p.1.1 * expTerm b p.1.2) *
          (∑' q : (Finset.HasAntidiagonal.antidiagonal v),
            expTerm a q.1.1 * expTerm b q.1.2) := by
      have hu : Summable (fun p : (Finset.HasAntidiagonal.antidiagonal u) =>
          ‖expTerm a p.1.1 * expTerm b p.1.2‖) := Summable.of_finite
      have hv : Summable (fun q : (Finset.HasAntidiagonal.antidiagonal v) =>
          ‖expTerm a q.1.1 * expTerm b q.1.2‖) := Summable.of_finite
      rw [tsum_mul_tsum_of_summable_norm hu hv]
      apply tsum_congr
      rintro ⟨p, q⟩
      unfold pairTerm
      ring
    _ = (∑ p ∈ Finset.HasAntidiagonal.antidiagonal u,
            expTerm a p.1 * expTerm b p.2) *
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal v,
            expTerm a q.1 * expTerm b q.2 := by
      rw [Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal u)
          (fun p : ℕ × ℕ => expTerm a p.1 * expTerm b p.2),
        Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal v)
          (fun q : ℕ × ℕ => expTerm a q.1 * expTerm b q.2)]
    _ = expTerm (a + b) u * expTerm (a + b) v := by
      rw [sum_antidiagonal_expTerm, sum_antidiagonal_expTerm]
    _ = pairTerm (a + b) (u, v) := rfl

/-- The alternative fibering by the two sums of Poisson indices computes a
single Bessel coefficient at time `a + b`. -/
lemma tsum_productPairTerm_diff_fiber_eq_besselSeries (a b : ℝ) (n : ℤ) :
    (∑' x : (poissonDiff ∘ addPoissonPairs) ⁻¹' {n},
      productPairTerm a b x.1) = besselSeries (a + b) n.natAbs := by
  rw [tsum_fiber_comp (summable_productPairTerm a b)
    addPoissonPairs poissonDiff n]
  have hinner (uv : ℕ × ℕ) :
      (∑' x : addPoissonPairs ⁻¹' {uv}, productPairTerm a b x.1) =
        pairTerm (a + b) uv := by
    rcases uv with ⟨u, v⟩
    exact tsum_productPairTerm_addPoissonPairs_fiber a b u v
  simp only [hinner]
  change (∑' uv : ((fun uv : ℕ × ℕ =>
    (uv.1 : ℤ) - (uv.2 : ℤ)) ⁻¹' {n}), pairTerm (a + b) uv.1) = _
  exact tsum_diagonal (a + b) n

/-- Exact addition theorem for the two-sided integer Bessel coefficients.
This includes all negative indices; no case split on `natAbs` is needed. -/
theorem besselSeries_natAbs_discreteConv (a b : ℝ) :
    discreteConv (fun k : ℤ => besselSeries a k.natAbs)
      (fun k : ℤ => besselSeries b k.natAbs) =
        (fun n : ℤ => besselSeries (a + b) n.natAbs) := by
  funext n
  calc
    discreteConv (fun k : ℤ => besselSeries a k.natAbs)
        (fun k : ℤ => besselSeries b k.natAbs) n =
        ∑' x : (((fun kl : ℤ × ℤ => kl.1 + kl.2) ∘ poissonDiffProd) ⁻¹' {n}),
          productPairTerm a b x.1 :=
      (tsum_productPairTerm_diff_fiber_eq_discreteConv a b n).symm
    _ = ∑' x : (poissonDiff ∘ addPoissonPairs) ⁻¹' {n},
          productPairTerm a b x.1 := by
      have hmap : (fun kl : ℤ × ℤ => kl.1 + kl.2) ∘ poissonDiffProd =
          poissonDiff ∘ addPoissonPairs := by
        funext x
        exact (poissonDiff_addPoissonPairs x).symm
      rw [hmap]
    _ = besselSeries (a + b) n.natAbs :=
      tsum_productPairTerm_diff_fiber_eq_besselSeries a b n

/-- The normalized Skellam kernels form a convolution semigroup.  The proof
keeps the scalar exponentials outside the absolutely convergent Bessel
coefficient sums. -/
theorem classicalWalkKernel_discreteConv_add (a b : ℝ) :
    discreteConv (classicalWalkKernel a) (classicalWalkKernel b) =
      classicalWalkKernel (a + b) := by
  funext n
  unfold discreteConv
  calc
    (∑' k : ℤ, classicalWalkKernel a k * classicalWalkKernel b (n - k)) =
        ∑' k : ℤ, (Real.exp (-2 * a) * Real.exp (-2 * b)) *
          (besselSeries a k.natAbs * besselSeries b (n - k).natAbs) := by
      apply tsum_congr
      intro k
      rw [classicalWalkKernel, classicalWalkKernel,
        modifiedBesselI_two_mul, modifiedBesselI_two_mul]
      ring
    _ = (Real.exp (-2 * a) * Real.exp (-2 * b)) *
          ∑' k : ℤ, besselSeries a k.natAbs * besselSeries b (n - k).natAbs :=
      tsum_mul_left
    _ = (Real.exp (-2 * a) * Real.exp (-2 * b)) *
          besselSeries (a + b) n.natAbs := by
      rw [show (∑' k : ℤ, besselSeries a k.natAbs *
        besselSeries b (n - k).natAbs) = besselSeries (a + b) n.natAbs from
          congrFun (besselSeries_natAbs_discreteConv a b) n]
    _ = classicalWalkKernel (a + b) n := by
      have he : Real.exp (-2 * a) * Real.exp (-2 * b) =
          Real.exp (-2 * (a + b)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, classicalWalkKernel, modifiedBesselI_two_mul]

/-- The exact half-time identity used by the second-difference estimate in
`lem:mult`, for the already integrated kernel definition. -/
theorem classicalWalkKernel_convolution_square (s : ℝ) :
    classicalWalkKernel s =
      discreteConv (classicalWalkKernel (s / 2)) (classicalWalkKernel (s / 2)) := by
  have h := (classicalWalkKernel_discreteConv_add (s / 2) (s / 2)).symm
  simpa only [show s / 2 + s / 2 = s by ring] using h

/-- Convolution of product kernels factors into its two coordinates.  This is
the actual `productKernel` used by the heat-multiplier layer. -/
theorem discreteConv_productKernel_of_summable {f g u v : ℤ → ℝ}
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

/-- Lifting a one-dimensional semigroup identity to the product kernel. -/
theorem productKernel_eq_discreteConv_of_summable {f g h : ℤ → ℝ}
    (hsemi : h = discreteConv f g) (hf : Summable f) (hg : Summable g) :
    productKernel h = discreteConv (productKernel f) (productKernel g) := by
  funext z
  rw [hsemi]
  exact (discreteConv_productKernel_of_summable hf hg hf hg z).symm

/-- The actual two-dimensional `hP` premise for the classical walk, with no
remaining semigroup hypothesis. -/
theorem productHeat_classicalWalkKernel_convolution_square (s : ℝ) :
    productKernel (classicalWalkKernel s) =
      discreteConv (productKernel (classicalWalkKernel (s / 2)))
        (productKernel (classicalWalkKernel (s / 2))) := by
  exact productKernel_eq_discreteConv_of_summable
    (classicalWalkKernel_convolution_square s)
    (summable_classicalWalkKernel (s / 2))
    (summable_classicalWalkKernel (s / 2))

/-- Consumption by the integrated second-difference estimate.  The new
semigroup theorem and the previously proved order theorem discharge `hP` and
`hpm`; the central-value identity is explicitly the only remaining analytic
hypothesis here. -/
theorem summable_and_tsum_abs_double_product_difference_classicalWalkKernel_of_center
    {s : ℝ} (hs : 0 ≤ s)
    (hcenter : classicalWalkKernel (s / 2) 0 = returnAmplitude (s / 2))
    (a b : CardinalDirection) :
    Summable (fun z => |difference (directionVector b)
        (difference (directionVector a) (productKernel (classicalWalkKernel s))) z|) ∧
      (∑' z : ℤ × ℤ, |difference (directionVector b)
        (difference (directionVector a) (productKernel (classicalWalkKernel s))) z|) ≤
          32 / (1 + s) := by
  exact summable_and_tsum_abs_double_product_difference_le hs
    (productHeat_classicalWalkKernel_convolution_square s)
    (summable_classicalWalkKernel (s / 2)) (classicalWalkKernel_neg (s / 2))
    (classicalWalkKernel_succ_le_nat (by positivity : 0 ≤ s / 2))
    (classicalWalkKernel_nonneg (by positivity)) (tsum_classicalWalkKernel (s / 2))
    hcenter a b

end
end SquareIce.MassiveHeat
