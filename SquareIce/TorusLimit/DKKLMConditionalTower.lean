import SquareIce.TorusLimit.DKKLMTorusIsingFactors
import SquareIce.TorusLimit.FiniteMonotoneFKG

/-!
# Conditional FKG tower on a finite signed carrier

The first order on the state is the even-spin order, the second is inclusion
of positive open edges, and the third is inclusion of *closed* negative
edges. Thus the third coordinate is `-ω⁻`, exactly as in DKKLM Definition
15.1. No order is put on the raw auxiliary edges.

The main theorem is the generic tower step in (259). Its hypotheses are the
unnormalized marginal lattice condition, fibre FKG, and stochastic
monotonicity of fibre expectations. These are deliberately separate from
any identification of the actual reveal-conditioned E8 law. The final
theorems in this file are not themselves Lemma 18.5.
-/

open scoped BigOperators

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open SquareIce.TorusLimit
open SquareIce Environment.Torus

noncomputable section

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
variable [DistribLattice S] [DistribLattice X] [DistribLattice Y]

/-- The raw sum on one even-spin fibre. -/
def fibreMoment (w : S × X × Y → ℝ) (σ : S) (f : X × Y → ℝ) : ℝ :=
  ∑ z : X × Y, w (σ, z.1, z.2) * f z

/-- The unnormalized mass of one even-spin fibre. -/
def fibreMass (w : S × X × Y → ℝ) (σ : S) : ℝ :=
  fibreMoment w σ 1

/-- The expectation on a fibre, with the convention that an empty fibre has
expectation zero. -/
def fibreExpectation (w : S × X × Y → ℝ) (σ : S) (f : X × Y → ℝ) : ℝ :=
  fibreMoment w σ f / fibreMass w σ

/-- Total unnormalized mass. -/
def totalMass (w : S × X × Y → ℝ) : ℝ := ∑ σ, fibreMass w σ

/-- Total unnormalized moment. -/
def totalMoment (w : S × X × Y → ℝ) (F : S × X × Y → ℝ) : ℝ :=
  ∑ z : S × X × Y, w z * F z

/-- Normalized finite expectation. -/
def normalizedMoment (w : S × X × Y → ℝ) (F : S × X × Y → ℝ) : ℝ :=
  totalMoment w F / totalMass w

/-- Restrict a three-coordinate observable to the signed-edge fibre over
`σ`. -/
def fibreObservable (F : S × X × Y → ℝ) (σ : S) : X × Y → ℝ :=
  fun z => F (σ, z.1, z.2)

omit [Fintype S] [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma fibreMoment_nonneg {w : S × X × Y → ℝ} (hw : 0 ≤ w) (σ : S)
    {f : X × Y → ℝ} (hf : 0 ≤ f) : 0 ≤ fibreMoment w σ f := by
  unfold fibreMoment
  exact Finset.sum_nonneg fun z _ => mul_nonneg (hw _) (hf _)

omit [Fintype S] [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma fibreMass_nonneg {w : S × X × Y → ℝ} (hw : 0 ≤ w) (σ : S) :
    0 ≤ fibreMass w σ :=
  fibreMoment_nonneg hw σ (fun _ => zero_le_one)

omit [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma totalMass_nonneg {w : S × X × Y → ℝ} (hw : 0 ≤ w) : 0 ≤ totalMass w :=
  Finset.sum_nonneg fun σ _ => fibreMass_nonneg hw σ

omit [Fintype S] [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma fibreExpectation_nonneg {w : S × X × Y → ℝ} (hw : 0 ≤ w) (σ : S)
    {f : X × Y → ℝ} (hf : 0 ≤ f) : 0 ≤ fibreExpectation w σ f :=
  div_nonneg (fibreMoment_nonneg hw σ hf) (fibreMass_nonneg hw σ)

omit [Fintype S] [Fintype X] [Fintype Y] [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma fibreObservable_nonneg {F : S × X × Y → ℝ} (hF : 0 ≤ F) (σ : S) :
    0 ≤ fibreObservable F σ := fun _ => hF _

omit [Fintype S] [Fintype X] [Fintype Y] in
lemma monotone_fibreObservable {F : S × X × Y → ℝ} (hF : Monotone F) (σ : S) :
    Monotone (fibreObservable F σ) := by
  intro z z' hzz'
  exact hF (show (σ, z.1, z.2) ≤ (σ, z'.1, z'.2) from ⟨le_rfl, hzz'⟩)

omit [Fintype S] [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma fibreMoment_eq_zero_of_mass_eq_zero {w : S × X × Y → ℝ} (hw : 0 ≤ w)
    (σ : S) (hσ : fibreMass w σ = 0) (f : X × Y → ℝ) :
    fibreMoment w σ f = 0 := by
  have hz (z : X × Y) : w (σ, z.1, z.2) = 0 := by
    have hsum : ∑ z : X × Y, w (σ, z.1, z.2) = 0 := by
      simpa only [fibreMass, fibreMoment, Pi.one_apply, mul_one] using hσ
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun z : X × Y => w (σ, z.1, z.2)) (fun z _ => hw (σ, z.1, z.2))).mp hsum
    exact hz' z (Finset.mem_univ z)
  unfold fibreMoment
  simp only [hz, zero_mul, Finset.sum_const_zero]

omit [Fintype S] [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma fibreExpectation_mono_of_le {w : S × X × Y → ℝ} (hw : 0 ≤ w)
    (σ : S) {f g : X × Y → ℝ} (hfg : f ≤ g) :
    fibreExpectation w σ f ≤ fibreExpectation w σ g := by
  apply div_le_div_of_nonneg_right _ (fibreMass_nonneg hw σ)
  unfold fibreMoment
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hfg z) (hw _)

omit [Fintype S] in
/-- Fibre-wise stochastic monotonicity for every fixed increasing observable,
together with monotonicity of the full observable, gives monotonicity of the
conditional means used in the tower proof. -/
lemma monotone_fibreExpectation_fibreObservable {w : S × X × Y → ℝ}
    (hw : 0 ≤ w)
    (hmono : ∀ f : X × Y → ℝ, 0 ≤ f → Monotone f →
      Monotone (fun σ => fibreExpectation w σ f))
    {F : S × X × Y → ℝ} (hF : 0 ≤ F) (hF_mono : Monotone F) :
    Monotone (fun σ => fibreExpectation w σ (fibreObservable F σ)) := by
  intro σ τ hστ
  calc
    fibreExpectation w σ (fibreObservable F σ) ≤
        fibreExpectation w τ (fibreObservable F σ) :=
      hmono (fibreObservable F σ) (fibreObservable_nonneg hF σ)
        (monotone_fibreObservable hF_mono σ) hστ
    _ ≤ fibreExpectation w τ (fibreObservable F τ) :=
      fibreExpectation_mono_of_le hw τ (fun z =>
        hF_mono (show (σ, z.1, z.2) ≤ (τ, z.1, z.2) from ⟨hστ, le_rfl⟩))

omit [Fintype S] [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma fibreMass_mul_expectation {w : S × X × Y → ℝ} (hw : 0 ≤ w)
    (σ : S) (f : X × Y → ℝ) :
    fibreMass w σ * fibreExpectation w σ f = fibreMoment w σ f := by
  by_cases hσ : fibreMass w σ = 0
  · rw [hσ, zero_mul, fibreMoment_eq_zero_of_mass_eq_zero hw σ hσ]
  · exact mul_div_cancel₀ _ hσ

omit [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma totalMoment_eq_sum_mass_mul_expectation {w : S × X × Y → ℝ}
    (hw : 0 ≤ w) (F : S × X × Y → ℝ) :
    totalMoment w F = ∑ σ, fibreMass w σ * fibreExpectation w σ (fibreObservable F σ) := by
  rw [totalMoment, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  rw [fibreMass_mul_expectation hw]
  unfold fibreMoment fibreObservable
  rw [Fintype.sum_prod_type]

/-- The two signed factors on a product fibre. -/
def signedProductWeight (p : X → ℝ) (m : Y → ℝ) : X × Y → ℝ :=
  fun z => p z.1 * m z.2

omit [Fintype X] [Fintype Y] [DistribLattice X] [DistribLattice Y] in
lemma signedProductWeight_nonneg {p : X → ℝ} {m : Y → ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) : 0 ≤ signedProductWeight p m :=
  fun z => mul_nonneg (hp z.1) (hm z.2)

omit [Fintype X] [Fintype Y] in
/-- Product independence turns separate lattice conditions into the lattice
condition for the pair `(ω⁺, -ω⁻)`. -/
lemma signedProductWeight_lattice {p : X → ℝ} {m : Y → ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hp_lattice : ∀ x x', p x * p x' ≤ p (x ⊓ x') * p (x ⊔ x'))
    (hm_lattice : ∀ y y', m y * m y' ≤ m (y ⊓ y') * m (y ⊔ y')) :
    ∀ z z', signedProductWeight p m z * signedProductWeight p m z' ≤
      signedProductWeight p m (z ⊓ z') * signedProductWeight p m (z ⊔ z') := by
  intro z z'
  have h := mul_le_mul (hp_lattice z.1 z'.1) (hm_lattice z.2 z'.2)
    (mul_nonneg (hm _) (hm _)) (mul_nonneg (hp _) (hp _))
  simpa only [signedProductWeight, Prod.fst_inf, Prod.snd_inf, Prod.fst_sup,
    Prod.snd_sup, mul_mul_mul_comm] using h


omit [Fintype S] [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma sum_signedProductWeight (p : X → ℝ) (m : Y → ℝ) :
    (∑ z, signedProductWeight p m z) = (∑ x, p x) * (∑ y, m y) := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [signedProductWeight]
  rw [← Finset.sum_mul_sum]

/-- Conditional FKG for the independent pair of signed fields. -/
theorem signedProductWeight_fkg {p : X → ℝ} {m : Y → ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hp_lattice : ∀ x x', p x * p x' ≤ p (x ⊓ x') * p (x ⊔ x'))
    (hm_lattice : ∀ y y', m y * m y' ≤ m (y ⊓ y') * m (y ⊔ y'))
    {f g : X × Y → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf_mono : Monotone f) (hg_mono : Monotone g) :
    (∑ z, signedProductWeight p m z * f z) *
        (∑ z, signedProductWeight p m z * g z) ≤
      (∑ z, signedProductWeight p m z) *
        ∑ z, signedProductWeight p m z * (f z * g z) := by
  classical
  exact fkg f g (signedProductWeight p m) (signedProductWeight_nonneg hp hm)
    hf hg hf_mono hg_mono (signedProductWeight_lattice hp hm hp_lattice hm_lattice)


omit [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma totalMass_eq_sum_weight (w : S × X × Y → ℝ) :
    totalMass w = ∑ z : S × X × Y, w z := by
  simp only [totalMass, fibreMass, fibreMoment, Fintype.sum_prod_type,
    Pi.one_apply, mul_one]


omit [Fintype S] [Fintype X] [Fintype Y] [DistribLattice S] in
/-- Ordered cross-lattice condition for two independent product laws. The
third coordinate may be an order dual, which is the `−ω⁻` sign convention. -/
lemma signedProductWeight_cross_lattice {p p' : X → ℝ} {m m' : Y → ℝ}
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (hp_cross : ∀ x x', p x * p' x' ≤ p (x ⊓ x') * p' (x ⊔ x'))
    (hm_cross : ∀ y y', m y * m' y' ≤ m (y ⊓ y') * m' (y ⊔ y')) :
    ∀ z z', signedProductWeight p m z * signedProductWeight p' m' z' ≤
      signedProductWeight p m (z ⊓ z') * signedProductWeight p' m' (z ⊔ z') := by
  intro z z'
  have h := mul_le_mul (hp_cross z.1 z'.1) (hm_cross z.2 z'.2)
    (mul_nonneg (hm _) (hm' _)) (mul_nonneg (hp _) (hp' _))
  simpa only [signedProductWeight, Prod.fst_inf, Prod.snd_inf, Prod.fst_sup,
    Prod.snd_sup, mul_mul_mul_comm] using h

/-- Stochastic comparison of two independent joint signed-edge laws. The
cross-lattice inputs are precisely what the two separate Ising comparisons
provide, after reversing the negative-edge order. -/
theorem signedProductWeight_monotone_expectation {p p' : X → ℝ} {m m' : Y → ℝ}
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (hp_cross : ∀ x x', p x * p' x' ≤ p (x ⊓ x') * p' (x ⊔ x'))
    (hm_cross : ∀ y y', m y * m' y' ≤ m (y ⊓ y') * m' (y ⊔ y'))
    {f : X × Y → ℝ} (hf : 0 ≤ f) (hf_mono : Monotone f) :
    (∑ z, signedProductWeight p m z * f z) * (∑ z, signedProductWeight p' m' z) ≤
      (∑ z, signedProductWeight p m z) *
        ∑ z, signedProductWeight p' m' z * f z := by
  classical
  have hW := signedProductWeight_nonneg hp hm
  have hW' := signedProductWeight_nonneg hp' hm'
  apply four_functions_theorem_univ _ _ _ _ (mul_nonneg hW hf) hW' hW (mul_nonneg hW' hf)
  intro z z'
  have h := signedProductWeight_cross_lattice hp hp' hm hm' hp_cross hm_cross z z'
  simpa only [Pi.mul_apply, mul_right_comm _ (f z), ← mul_assoc] using
    mul_le_mul h (hf_mono le_sup_left) (hf z) (mul_nonneg (hW _) (hW' _))

/-- Normalized form of the product-fibre stochastic comparison, with both
positive denominators retained explicitly. -/
theorem signedProductWeight_expectation_le {p p' : X → ℝ} {m m' : Y → ℝ}
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (hp_cross : ∀ x x', p x * p' x' ≤ p (x ⊓ x') * p' (x ⊔ x'))
    (hm_cross : ∀ y y', m y * m' y' ≤ m (y ⊓ y') * m' (y ⊔ y'))
    {f : X × Y → ℝ} (hf : 0 ≤ f) (hf_mono : Monotone f)
    (hZ : 0 < ∑ z, signedProductWeight p m z)
    (hZ' : 0 < ∑ z, signedProductWeight p' m' z) :
    (∑ z, signedProductWeight p m z * f z) / (∑ z, signedProductWeight p m z) ≤
      (∑ z, signedProductWeight p' m' z * f z) / (∑ z, signedProductWeight p' m' z) := by
  apply (div_le_div_iff₀ hZ hZ').mpr
  rw [mul_comm _ (∑ z, signedProductWeight p m z)]
  exact signedProductWeight_monotone_expectation hp hp' hm hm' hp_cross hm_cross hf hf_mono

/-- The nonnegative-observable form of the tower argument in (259).
`hfibre` is conditional FKG on the two signed fields and `hmono` is
stochastic monotonicity of their joint law in the even spins. -/
theorem totalMoment_mul_le_of_conditional_nonneg {w : S × X × Y → ℝ}
    (hw : 0 ≤ w)
    (hmarginal : ∀ σ τ, fibreMass w σ * fibreMass w τ ≤
      fibreMass w (σ ⊓ τ) * fibreMass w (σ ⊔ τ))
    (hfibre : ∀ σ, 0 < fibreMass w σ → ∀ f g : X × Y → ℝ,
      0 ≤ f → 0 ≤ g → Monotone f → Monotone g →
        fibreMoment w σ f * fibreMoment w σ g ≤
          fibreMass w σ * fibreMoment w σ (fun z => f z * g z))
    (hmono : ∀ f : X × Y → ℝ, 0 ≤ f → Monotone f →
      Monotone (fun σ => fibreExpectation w σ f))
    {F G : S × X × Y → ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hF_mono : Monotone F) (hG_mono : Monotone G) :
    totalMoment w F * totalMoment w G ≤
      totalMass w * totalMoment w (fun z => F z * G z) := by
  classical
  let A := fun σ => fibreExpectation w σ (fibreObservable F σ)
  let B := fun σ => fibreExpectation w σ (fibreObservable G σ)
  let C := fun σ => fibreExpectation w σ (fibreObservable (fun z => F z * G z) σ)
  have hA : 0 ≤ A := fun σ => fibreExpectation_nonneg hw σ (fibreObservable_nonneg hF σ)
  have hB : 0 ≤ B := fun σ => fibreExpectation_nonneg hw σ (fibreObservable_nonneg hG σ)
  have hA_mono : Monotone A := monotone_fibreExpectation_fibreObservable hw hmono hF hF_mono
  have hB_mono : Monotone B := monotone_fibreExpectation_fibreObservable hw hmono hG hG_mono
  have hspin := fkg A B (fibreMass w) (fibreMass_nonneg hw) hA hB
    hA_mono hB_mono hmarginal
  have hterm (σ : S) : fibreMass w σ * (A σ * B σ) ≤ fibreMass w σ * C σ := by
    by_cases hzero : fibreMass w σ = 0
    · simp [hzero]
    have hpos : 0 < fibreMass w σ := lt_of_le_of_ne (fibreMass_nonneg hw σ) (Ne.symm hzero)
    have hc := hfibre σ hpos (fibreObservable F σ) (fibreObservable G σ)
      (fibreObservable_nonneg hF σ) (fibreObservable_nonneg hG σ)
      (monotone_fibreObservable hF_mono σ) (monotone_fibreObservable hG_mono σ)
    have hid : fibreMass w σ *
        (fibreMoment w σ (fibreObservable F σ) / fibreMass w σ *
          (fibreMoment w σ (fibreObservable G σ) / fibreMass w σ)) =
        (fibreMoment w σ (fibreObservable F σ) *
          fibreMoment w σ (fibreObservable G σ)) / fibreMass w σ := by
      field_simp
    change fibreMass w σ *
      (fibreMoment w σ (fibreObservable F σ) / fibreMass w σ *
        (fibreMoment w σ (fibreObservable G σ) / fibreMass w σ)) ≤
      fibreMass w σ * (fibreMoment w σ
        (fibreObservable (fun z => F z * G z) σ) / fibreMass w σ)
    rw [hid, mul_div_cancel₀ _ hzero]
    apply (div_le_iff₀ hpos).mpr
    have hc' : fibreMoment w σ (fibreObservable F σ) *
        fibreMoment w σ (fibreObservable G σ) ≤
        fibreMass w σ * fibreMoment w σ
          (fibreObservable (fun z => F z * G z) σ) := hc
    simpa only [mul_comm] using hc'
  have hsum : (∑ σ, fibreMass w σ * (A σ * B σ)) ≤
      totalMoment w (fun z => F z * G z) := by
    rw [totalMoment_eq_sum_mass_mul_expectation hw]
    exact Finset.sum_le_sum fun σ _ => hterm σ
  dsimp only [A, B] at hspin
  rw [← totalMoment_eq_sum_mass_mul_expectation hw F,
    ← totalMoment_eq_sum_mass_mul_expectation hw G] at hspin
  exact hspin.trans (mul_le_mul_of_nonneg_left hsum (totalMass_nonneg hw))

/-- Generic conditional FKG assembly for arbitrary real increasing
observables. The only marginal input is its lattice inequality; the fibre
inputs are exactly conditional FKG and conditional monotonicity. -/
theorem totalMoment_mul_le_of_conditional {w : S × X × Y → ℝ}
    (hw : 0 ≤ w)
    (hmarginal : ∀ σ τ, fibreMass w σ * fibreMass w τ ≤
      fibreMass w (σ ⊓ τ) * fibreMass w (σ ⊔ τ))
    (hfibre : ∀ σ, 0 < fibreMass w σ → ∀ f g : X × Y → ℝ,
      0 ≤ f → 0 ≤ g → Monotone f → Monotone g →
        fibreMoment w σ f * fibreMoment w σ g ≤
          fibreMass w σ * fibreMoment w σ (fun z => f z * g z))
    (hmono : ∀ f : X × Y → ℝ, 0 ≤ f → Monotone f →
      Monotone (fun σ => fibreExpectation w σ f))
    (F G : S × X × Y → ℝ) (hF_mono : Monotone F) (hG_mono : Monotone G) :
    totalMoment w F * totalMoment w G ≤
      totalMass w * totalMoment w (fun z => F z * G z) := by
  rw [totalMass_eq_sum_weight]
  exact weighted_fkg_of_monotone_of_nonneg_version w
    (fun F G hF hG hFm hGm => by
      simpa only [totalMoment, totalMass_eq_sum_weight] using
        totalMoment_mul_le_of_conditional_nonneg hw hmarginal hfibre hmono hF hG hFm hGm)
    F G hF_mono hG_mono

/-- Normalized covariance form of the finite conditional FKG tower. -/
theorem normalizedMoment_mul_le_of_conditional {w : S × X × Y → ℝ}
    (hw : 0 ≤ w) (hpositive : 0 < totalMass w)
    (hmarginal : ∀ σ τ, fibreMass w σ * fibreMass w τ ≤
      fibreMass w (σ ⊓ τ) * fibreMass w (σ ⊔ τ))
    (hfibre : ∀ σ, 0 < fibreMass w σ → ∀ f g : X × Y → ℝ,
      0 ≤ f → 0 ≤ g → Monotone f → Monotone g →
        fibreMoment w σ f * fibreMoment w σ g ≤
          fibreMass w σ * fibreMoment w σ (fun z => f z * g z))
    (hmono : ∀ f : X × Y → ℝ, 0 ≤ f → Monotone f →
      Monotone (fun σ => fibreExpectation w σ f))
    (F G : S × X × Y → ℝ) (hF_mono : Monotone F) (hG_mono : Monotone G) :
    normalizedMoment w F * normalizedMoment w G ≤
      normalizedMoment w (fun z => F z * G z) := by
  have h := totalMoment_mul_le_of_conditional hw hmarginal hfibre hmono F G hF_mono hG_mono
  unfold normalizedMoment
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hpositive hpositive) hpositive).mpr
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left h hpositive.le

/-- Restrict a signed weight to a sublattice of even spins. -/
def spinRestrictWeight (T : Sublattice S) (w : S × X × Y → ℝ) :
    T × X × Y → ℝ := fun z => w (z.1.1, z.2.1, z.2.2)

/-- Restrict an observable to a sublattice of even spins. -/
def spinRestrictObservable (T : Sublattice S) (F : S × X × Y → ℝ) :
    T × X × Y → ℝ := fun z => F (z.1.1, z.2.1, z.2.2)

omit [Fintype S] [Fintype X] [Fintype Y] in
lemma monotone_spinRestrictObservable (T : Sublattice S) {F : S × X × Y → ℝ}
    (hF : Monotone F) : Monotone (spinRestrictObservable T F) := by
  intro z z' hzz'
  exact hF hzz'

omit [DistribLattice S] [DistribLattice X] [DistribLattice Y] in
lemma totalMoment_one_eq_totalMass (w : S × X × Y → ℝ) :
    totalMoment w 1 = totalMass w := by
  rw [totalMoment, totalMass_eq_sum_weight]
  simp only [Pi.one_apply, mul_one]

omit [DistribLattice X] [DistribLattice Y] in
lemma totalMoment_spinRestrict {w : S × X × Y → ℝ} (hw : 0 ≤ w)
    (T : Sublattice S) [Fintype T] (hsupport : ∀ σ : S, σ ∉ T → fibreMass w σ = 0)
    (F : S × X × Y → ℝ) :
    totalMoment (spinRestrictWeight T w) (spinRestrictObservable T F) = totalMoment w F := by
  classical
  rw [totalMoment, totalMoment, Fintype.sum_prod_type, Fintype.sum_prod_type]
  symm
  let q := fun σ : S => ∑ z : X × Y, w (σ, z.1, z.2) * F (σ, z.1, z.2)
  have hzero (σ : S) (hσ : σ ∉ T) : q σ = 0 := by
    have h := fibreMoment_eq_zero_of_mass_eq_zero hw σ (hsupport σ hσ) (fibreObservable F σ)
    exact h
  calc
    (∑ σ : S, q σ) = ∑ σ ∈ Finset.univ.filter (fun σ => σ ∈ T), q σ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro σ _ hσ
      exact hzero σ (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hσ)
    _ = ∑ σ : T, q σ := by
      apply Finset.sum_subtype
      intro σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Conditional FKG tower retaining an exact reveal-compatible spin
sublattice. Zero-mass incompatible spins remain in the original carrier but
are absent from every displayed moment by `hsupport`. Fibre monotonicity is
required only inside that sublattice. -/
theorem totalMoment_mul_le_of_conditional_sublattice {w : S × X × Y → ℝ}
    (hw : 0 ≤ w) (T : Sublattice S)
    (hsupport : ∀ σ : S, σ ∉ T → fibreMass w σ = 0)
    (hmarginal : ∀ σ τ, fibreMass w σ * fibreMass w τ ≤
      fibreMass w (σ ⊓ τ) * fibreMass w (σ ⊔ τ))
    (hfibre : ∀ σ, 0 < fibreMass w σ → ∀ f g : X × Y → ℝ,
      0 ≤ f → 0 ≤ g → Monotone f → Monotone g →
        fibreMoment w σ f * fibreMoment w σ g ≤
          fibreMass w σ * fibreMoment w σ (fun z => f z * g z))
    (hmono : ∀ f : X × Y → ℝ, 0 ≤ f → Monotone f →
      ∀ σ : S, σ ∈ T → ∀ τ : S, τ ∈ T → σ ≤ τ →
        fibreExpectation w σ f ≤ fibreExpectation w τ f)
    (F G : S × X × Y → ℝ) (hF_mono : Monotone F) (hG_mono : Monotone G) :
    totalMoment w F * totalMoment w G ≤
      totalMass w * totalMoment w (fun z => F z * G z) := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  let wr := spinRestrictWeight T w
  have hwr : 0 ≤ wr := fun z => hw _
  have hmr : ∀ σ τ : T, fibreMass wr σ * fibreMass wr τ ≤
      fibreMass wr (σ ⊓ τ) * fibreMass wr (σ ⊔ τ) := by
    intro σ τ
    exact hmarginal σ.1 τ.1
  have hfr : ∀ σ : T, 0 < fibreMass wr σ → ∀ f g : X × Y → ℝ,
      0 ≤ f → 0 ≤ g → Monotone f → Monotone g →
        fibreMoment wr σ f * fibreMoment wr σ g ≤
          fibreMass wr σ * fibreMoment wr σ (fun z => f z * g z) := by
    intro σ hσ f g hf hg hfm hgm
    exact hfibre σ.1 hσ f g hf hg hfm hgm
  have hmonor : ∀ f : X × Y → ℝ, 0 ≤ f → Monotone f →
      Monotone (fun σ : T => fibreExpectation wr σ f) := by
    intro f hf hfm σ τ hστ
    exact hmono f hf hfm σ.1 σ.2 τ.1 τ.2 hστ
  have h := totalMoment_mul_le_of_conditional hwr hmr hfr hmonor
    (spinRestrictObservable T F) (spinRestrictObservable T G)
    (monotone_spinRestrictObservable T hF_mono) (monotone_spinRestrictObservable T hG_mono)
  change totalMoment (spinRestrictWeight T w) (spinRestrictObservable T F) *
      totalMoment (spinRestrictWeight T w) (spinRestrictObservable T G) ≤
    totalMass wr * totalMoment (spinRestrictWeight T w)
      (spinRestrictObservable T (fun z => F z * G z)) at h
  rw [totalMoment_spinRestrict hw T hsupport F,
    totalMoment_spinRestrict hw T hsupport G,
    totalMoment_spinRestrict hw T hsupport (fun z => F z * G z)] at h
  have hmass : totalMass wr = totalMass w := by
    rw [← totalMoment_one_eq_totalMass, ← totalMoment_one_eq_totalMass]
    exact totalMoment_spinRestrict hw T hsupport 1
  rwa [hmass] at h

/-- Positive-normalizer covariance form on an exact reveal-compatible spin
sublattice. -/
theorem normalizedMoment_mul_le_of_conditional_sublattice {w : S × X × Y → ℝ}
    (hw : 0 ≤ w) (hpositive : 0 < totalMass w) (T : Sublattice S)
    (hsupport : ∀ σ : S, σ ∉ T → fibreMass w σ = 0)
    (hmarginal : ∀ σ τ, fibreMass w σ * fibreMass w τ ≤
      fibreMass w (σ ⊓ τ) * fibreMass w (σ ⊔ τ))
    (hfibre : ∀ σ, 0 < fibreMass w σ → ∀ f g : X × Y → ℝ,
      0 ≤ f → 0 ≤ g → Monotone f → Monotone g →
        fibreMoment w σ f * fibreMoment w σ g ≤
          fibreMass w σ * fibreMoment w σ (fun z => f z * g z))
    (hmono : ∀ f : X × Y → ℝ, 0 ≤ f → Monotone f →
      ∀ σ : S, σ ∈ T → ∀ τ : S, τ ∈ T → σ ≤ τ →
        fibreExpectation w σ f ≤ fibreExpectation w τ f)
    (F G : S × X × Y → ℝ) (hF_mono : Monotone F) (hG_mono : Monotone G) :
    normalizedMoment w F * normalizedMoment w G ≤
      normalizedMoment w (fun z => F z * G z) := by
  have h := totalMoment_mul_le_of_conditional_sublattice hw T hsupport hmarginal hfibre
    hmono F G hF_mono hG_mono
  unfold normalizedMoment
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hpositive hpositive) hpositive).mpr
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left h hpositive.le

/-- The signed torus carrier. The second Boolean field is `ω⁺`; the third is
`ω⁻` with its order reversed, as in `(ω⁺, -ω⁻)`. -/
abbrev TorusSignedState (L : ℕ) :=
  (Vertex L → Bool) × (Vertex L → Bool) × OrderDual (Vertex L → Bool)

/-- Positive signed dual-Ising weight on the literal odd torus graph. -/
noncomputable def torusPlusDualIsingWeight {L : ℕ} [NeZero L] (hL : Even L)
    (c : ℝ) (Q Qplus : Finset (Vertex L)) (σ b : Vertex L → Bool) : ℝ :=
  dualIsingWeight (fun x => (torusOddDiagonal hL x).1)
    (fun x => (torusOddDiagonal hL x).2)
    (torusSignedCoupling true Q Qplus c⁻¹ σ) b

/-- Negative signed dual-Ising weight. Its carrier is subsequently placed in
`OrderDual`, so the values remain the raw negative open-edge indicators. -/
noncomputable def torusMinusDualIsingWeight {L : ℕ} [NeZero L] (hL : Even L)
    (c : ℝ) (Q Qminus : Finset (Vertex L)) (σ : Vertex L → Bool)
    (b : OrderDual (Vertex L → Bool)) : ℝ :=
  dualIsingWeight (fun x => (torusOddDiagonal hL x).1)
    (fun x => (torusOddDiagonal hL x).2)
    (torusSignedCoupling false Q Qminus c⁻¹ σ) b

/-- Canonical product weight on the signed torus carrier. Identification with
an actual E8 reveal-conditioned law is a separate theorem and is not assumed
here. -/
noncomputable def torusSignedJointWeight {L : ℕ} [NeZero L] (hL : Even L)
    (c : ℝ) (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (z : TorusSignedState L) : ℝ := by
  classical
  exact if ∀ x ∈ R, z.1 x = ξ x then
    c ^ (spinEvenAgreements z.1).card *
      signedProductWeight (torusPlusDualIsingWeight hL c Q Qplus z.1)
        (torusMinusDualIsingWeight hL c Q Qminus z.1) z.2
    else 0

/-- The exact lattice of spins satisfying the fixed-spin half of Definition
15.3. -/
def fixedEvenSpinSublattice {L : ℕ} (R : Finset (Vertex L)) (ξ : Vertex L → Bool) :
    Sublattice (Vertex L → Bool) where
  carrier := {σ | ∀ x ∈ R, σ x = ξ x}
  supClosed' := by
    intro σ hσ τ hτ x hx
    simp only [Pi.sup_apply, hσ x hx, hτ x hx, sup_idem]
  infClosed' := by
    intro σ hσ τ hτ x hx
    simp only [Pi.inf_apply, hσ x hx, hτ x hx, inf_idem]

lemma fixedEvenSpinSublattice_mem {L : ℕ} {R : Finset (Vertex L)}
    {ξ σ : Vertex L → Bool} :
    σ ∈ fixedEvenSpinSublattice R ξ ↔ ∀ x ∈ R, σ x = ξ x := Iff.rfl

lemma torusPlusDualIsingWeight_nonneg {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (Q Qplus : Finset (Vertex L)) (σ b : Vertex L → Bool) :
    0 ≤ torusPlusDualIsingWeight hL c Q Qplus σ b := by
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hc), inv_le_one_of_one_le₀ hc⟩
  exact dualIsingWeight_nonneg _ _ (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹ hr σ).1
    (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹ hr σ).2 b

lemma torusMinusDualIsingWeight_nonneg {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (Q Qminus : Finset (Vertex L)) (σ b : Vertex L → Bool) :
    0 ≤ torusMinusDualIsingWeight hL c Q Qminus σ b := by
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hc), inv_le_one_of_one_le₀ hc⟩
  exact dualIsingWeight_nonneg _ _ (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹ hr σ).1
    (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹ hr σ).2 b

lemma torusSignedJointWeight_nonneg {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool) :
    0 ≤ torusSignedJointWeight hL c R Q Qplus Qminus ξ := by
  classical
  intro z
  unfold torusSignedJointWeight
  split
  · exact mul_nonneg (pow_nonneg (zero_le_one.trans hc) _)
      (signedProductWeight_nonneg
        (torusPlusDualIsingWeight_nonneg hL hc Q Qplus z.1)
        (torusMinusDualIsingWeight_nonneg hL hc Q Qminus z.1) z.2)
  · exact le_rfl

/-- Summing the two independent signed factors gives exactly the canonical
factorized even-spin weight, including the fixed-spin indicator. -/
theorem fibreMass_torusSignedJointWeight {L : ℕ} [NeZero L] (hL : Even L)
    (c : ℝ) (R Q Qplus Qminus : Finset (Vertex L)) (ξ σ : Vertex L → Bool) :
    fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ =
      torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ σ := by
  classical
  by_cases hR : ∀ x ∈ R, σ x = ξ x
  · simp only [fibreMass, fibreMoment, torusSignedJointWeight, if_pos hR,
      Pi.one_apply, mul_one, torusFactorizedEvenSpinWeight]
    change (∑ z, c ^ (spinEvenAgreements σ).card *
      signedProductWeight (torusPlusDualIsingWeight hL c Q Qplus σ)
        (torusMinusDualIsingWeight hL c Q Qminus σ) z) = _
    rw [show (∑ z, c ^ (spinEvenAgreements σ).card *
        signedProductWeight (torusPlusDualIsingWeight hL c Q Qplus σ)
          (torusMinusDualIsingWeight hL c Q Qminus σ) z) =
        c ^ (spinEvenAgreements σ).card *
          ∑ z, signedProductWeight (torusPlusDualIsingWeight hL c Q Qplus σ)
            (torusMinusDualIsingWeight hL c Q Qminus σ) z by
      rw [Finset.mul_sum]]
    rw [sum_signedProductWeight]
    change c ^ (spinEvenAgreements σ).card *
      ((∑ b : Vertex L → Bool, torusPlusDualIsingWeight hL c Q Qplus σ b) *
        ∑ b : Vertex L → Bool, torusMinusDualIsingWeight hL c Q Qminus σ b) = _
    unfold torusPlusDualIsingWeight torusMinusDualIsingWeight torusSignedIsingPartition
    rw [← isingPartition_eq_sum_dualIsingWeight, ← isingPartition_eq_sum_dualIsingWeight]
    ring
  · unfold torusFactorizedEvenSpinWeight
    rw [if_neg hR]
    unfold fibreMass fibreMoment
    simp only [Pi.one_apply, mul_one]
    apply Finset.sum_eq_zero
    intro z _
    change (if ∀ x ∈ R, σ x = ξ x then _ else 0) = 0
    exact if_neg hR

lemma fibreMass_torusSignedJointWeight_eq_zero_of_notMem {L : ℕ} [NeZero L]
    (hL : Even L) (c : ℝ) (R Q Qplus Qminus : Finset (Vertex L))
    {ξ σ : Vertex L → Bool} (hσ : σ ∉ fixedEvenSpinSublattice R ξ) :
    fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ = 0 := by
  rw [fibreMass_torusSignedJointWeight]
  unfold torusFactorizedEvenSpinWeight
  exact if_neg (show ¬∀ x ∈ R, σ x = ξ x from hσ)

lemma torusSignedIsingPartition_inv_pos {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (s : Bool) (Q Qs : Finset (Vertex L)) (σ : Vertex L → Bool) :
    0 < torusSignedIsingPartition hL s Q Qs c⁻¹ σ := by
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hc), inv_le_one_of_one_le₀ hc⟩
  exact isingPartition_pos _ _ (torusSignedCoupling_mem_Icc s Q Qs c⁻¹ hr σ).1

lemma fibreMass_torusSignedJointWeight_pos_of_mem {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L))
    {ξ σ : Vertex L → Bool} (hσ : σ ∈ fixedEvenSpinSublattice R ξ) :
    0 < fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ := by
  rw [fibreMass_torusSignedJointWeight]
  unfold torusFactorizedEvenSpinWeight
  rw [if_pos (show ∀ x ∈ R, σ x = ξ x from hσ)]
  exact mul_pos
    (mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one hc) _)
      (torusSignedIsingPartition_inv_pos hL hc true Q Qplus σ))
    (torusSignedIsingPartition_inv_pos hL hc false Q Qminus σ)

lemma torusPlusDualIsingWeight_lattice {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (Q Qplus : Finset (Vertex L)) (σ b d : Vertex L → Bool) :
    torusPlusDualIsingWeight hL c Q Qplus σ b * torusPlusDualIsingWeight hL c Q Qplus σ d ≤
      torusPlusDualIsingWeight hL c Q Qplus σ (b ⊓ d) *
        torusPlusDualIsingWeight hL c Q Qplus σ (b ⊔ d) := by
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hc), inv_le_one_of_one_le₀ hc⟩
  simpa only [torusPlusDualIsingWeight, inf_idem, sup_idem] using
    dualIsingWeight_lattice (fun x => (torusOddDiagonal hL x).1)
      (fun x => (torusOddDiagonal hL x).2)
      (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹ hr σ).1
      (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹ hr σ).2
      (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹ hr σ).1
      (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹ hr σ).2 b d

lemma torusMinusDualIsingWeight_reverse_lattice {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (Q Qminus : Finset (Vertex L)) (σ : Vertex L → Bool)
    (b d : OrderDual (Vertex L → Bool)) :
    torusMinusDualIsingWeight hL c Q Qminus σ b * torusMinusDualIsingWeight hL c Q Qminus σ d ≤
      torusMinusDualIsingWeight hL c Q Qminus σ (b ⊓ d) *
        torusMinusDualIsingWeight hL c Q Qminus σ (b ⊔ d) := by
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hc), inv_le_one_of_one_le₀ hc⟩
  let W := dualIsingWeight (fun x => (torusOddDiagonal hL x).1)
    (fun x => (torusOddDiagonal hL x).2) (torusSignedCoupling false Q Qminus c⁻¹ σ)
  change W (show Vertex L → Bool from b) * W (show Vertex L → Bool from d) ≤
    W ((show Vertex L → Bool from b) ⊔ (show Vertex L → Bool from d)) *
      W ((show Vertex L → Bool from b) ⊓ (show Vertex L → Bool from d))
  have h := dualIsingWeight_lattice (fun x => (torusOddDiagonal hL x).1)
    (fun x => (torusOddDiagonal hL x).2)
    (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹ hr σ).1
    (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹ hr σ).2
    (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹ hr σ).1
    (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹ hr σ).2
    (show Vertex L → Bool from b) (show Vertex L → Bool from d)
  rw [inf_idem, sup_idem] at h
  exact h.trans_eq (mul_comm _ _)

lemma torusPlusCoupling_monotone {L : ℕ} [NeZero L] (Q Qplus : Finset (Vertex L))
    {r : ℝ} (hr : 0 ≤ r) {σ τ : Vertex L → Bool} (hστ : σ ≤ τ) :
    torusSignedCoupling true Q Qplus r σ ≤ torusSignedCoupling true Q Qplus r τ := by
  let a := torusSignedCoupling true Q Qplus r
  have hc := torusPlusCoupling_lattice Q Qplus r hr σ τ
  change a (σ ⊓ τ) = a σ ⊓ a τ ∧ a σ ⊔ a τ ≤ a (σ ⊔ τ) at hc
  have hs : σ ⊔ τ = τ := sup_eq_right.mpr hστ
  change a σ ≤ a τ
  rw [← hs]
  exact le_sup_left.trans hc.2

lemma torusMinusCoupling_antitone {L : ℕ} [NeZero L] (Q Qminus : Finset (Vertex L))
    {r : ℝ} (hr : 0 ≤ r) {σ τ : Vertex L → Bool} (hστ : σ ≤ τ) :
    torusSignedCoupling false Q Qminus r τ ≤ torusSignedCoupling false Q Qminus r σ := by
  let a := torusSignedCoupling false Q Qminus r
  have hc := torusMinusCoupling_lattice Q Qminus r hr σ τ
  change a (σ ⊔ τ) = a σ ⊓ a τ ∧ a σ ⊔ a τ ≤ a (σ ⊓ τ) at hc
  have hs : σ ⊔ τ = τ := sup_eq_right.mpr hστ
  change a τ ≤ a σ
  rw [← hs, hc.1]
  exact inf_le_left

lemma torusPlusDualIsingWeight_cross {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (Q Qplus : Finset (Vertex L))
    {σ τ : Vertex L → Bool} (hστ : σ ≤ τ) (b d : Vertex L → Bool) :
    torusPlusDualIsingWeight hL c Q Qplus σ b * torusPlusDualIsingWeight hL c Q Qplus τ d ≤
      torusPlusDualIsingWeight hL c Q Qplus σ (b ⊓ d) *
        torusPlusDualIsingWeight hL c Q Qplus τ (b ⊔ d) := by
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hc), inv_le_one_of_one_le₀ hc⟩
  have haa := torusPlusCoupling_monotone Q Qplus hr.1 hστ
  simpa only [torusPlusDualIsingWeight, inf_eq_left.mpr haa, sup_eq_right.mpr haa] using
    dualIsingWeight_lattice (fun x => (torusOddDiagonal hL x).1)
      (fun x => (torusOddDiagonal hL x).2)
      (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹ hr σ).1
      (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹ hr σ).2
      (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹ hr τ).1
      (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹ hr τ).2 b d

lemma torusMinusDualIsingWeight_reverse_cross {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (Q Qminus : Finset (Vertex L))
    {σ τ : Vertex L → Bool} (hστ : σ ≤ τ)
    (b d : OrderDual (Vertex L → Bool)) :
    torusMinusDualIsingWeight hL c Q Qminus σ b * torusMinusDualIsingWeight hL c Q Qminus τ d ≤
      torusMinusDualIsingWeight hL c Q Qminus σ (b ⊓ d) *
        torusMinusDualIsingWeight hL c Q Qminus τ (b ⊔ d) := by
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hc), inv_le_one_of_one_le₀ hc⟩
  have haa := torusMinusCoupling_antitone Q Qminus hr.1 hστ
  let Wσ := dualIsingWeight (fun x => (torusOddDiagonal hL x).1)
    (fun x => (torusOddDiagonal hL x).2) (torusSignedCoupling false Q Qminus c⁻¹ σ)
  let Wτ := dualIsingWeight (fun x => (torusOddDiagonal hL x).1)
    (fun x => (torusOddDiagonal hL x).2) (torusSignedCoupling false Q Qminus c⁻¹ τ)
  change Wσ (show Vertex L → Bool from b) * Wτ (show Vertex L → Bool from d) ≤
    Wσ ((show Vertex L → Bool from b) ⊔ (show Vertex L → Bool from d)) *
      Wτ ((show Vertex L → Bool from b) ⊓ (show Vertex L → Bool from d))
  have h := dualIsingWeight_lattice (fun x => (torusOddDiagonal hL x).1)
    (fun x => (torusOddDiagonal hL x).2)
    (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹ hr σ).1
    (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹ hr σ).2
    (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹ hr τ).1
    (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹ hr τ).2
    (show Vertex L → Bool from b) (show Vertex L → Bool from d)
  rw [inf_eq_right.mpr haa, sup_eq_left.mpr haa] at h
  exact h.trans_eq (mul_comm _ _)

/-- Fibre FKG for the canonical independent pair `(ω⁺, -ω⁻)`. The positive
mass hypothesis forces consistency with the fixed-spin reveal. -/
theorem torusSignedJointWeight_fibre_fkg {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L)) (ξ σ : Vertex L → Bool)
    (hpositive : 0 < fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ)
    (f g : (Vertex L → Bool) × OrderDual (Vertex L → Bool) → ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hf_mono : Monotone f) (hg_mono : Monotone g) :
    fibreMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ f *
        fibreMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ g ≤
      fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ *
        fibreMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ
          (fun z => f z * g z) := by
  classical
  by_cases hR : ∀ x ∈ R, σ x = ξ x
  · let w := torusSignedJointWeight hL c R Q Qplus Qminus ξ
    have hw : 0 ≤ w := torusSignedJointWeight_nonneg hL hc R Q Qplus Qminus ξ
    change fibreMoment w σ f * fibreMoment w σ g ≤ fibreMass w σ * fibreMoment w σ _
    simp only [fibreMass, fibreMoment, Pi.one_apply, mul_one]
    apply fkg f g (fun z => w (σ, z.1, z.2)) (fun z => hw _) hf hg hf_mono hg_mono
    intro z z'
    simp only [w, torusSignedJointWeight, if_pos hR]
    have hp := torusPlusDualIsingWeight_lattice hL hc Q Qplus σ z.1 z'.1
    have hm := torusMinusDualIsingWeight_reverse_lattice hL hc Q Qminus σ z.2 z'.2
    have hprod := mul_le_mul hp hm
      (mul_nonneg (torusMinusDualIsingWeight_nonneg hL hc Q Qminus σ _)
        (torusMinusDualIsingWeight_nonneg hL hc Q Qminus σ _))
      (mul_nonneg (torusPlusDualIsingWeight_nonneg hL hc Q Qplus σ _)
        (torusPlusDualIsingWeight_nonneg hL hc Q Qplus σ _))
    have h := mul_le_mul_of_nonneg_left hprod (sq_nonneg (c ^ (spinEvenAgreements σ).card))
    convert h using 1 <;> simp only [signedProductWeight, Prod.fst_inf, Prod.snd_inf,
      Prod.fst_sup, Prod.snd_sup] <;> ring
  · have hzero : fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ = 0 :=
      fibreMass_torusSignedJointWeight_eq_zero_of_notMem hL c R Q Qplus Qminus hR
    rw [hzero] at hpositive
    exact (lt_irrefl 0 hpositive).elim

lemma sum_torusPlusDualIsingWeight_pos {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (Q Qplus : Finset (Vertex L)) (σ : Vertex L → Bool) :
    0 < ∑ b, torusPlusDualIsingWeight hL c Q Qplus σ b := by
  unfold torusPlusDualIsingWeight
  rw [← isingPartition_eq_sum_dualIsingWeight]
  exact torusSignedIsingPartition_inv_pos hL hc true Q Qplus σ

lemma sum_torusMinusDualIsingWeight_pos {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (Q Qminus : Finset (Vertex L)) (σ : Vertex L → Bool) :
    0 < ∑ b : Vertex L → Bool, torusMinusDualIsingWeight hL c Q Qminus σ b := by
  unfold torusMinusDualIsingWeight
  rw [← isingPartition_eq_sum_dualIsingWeight]
  exact torusSignedIsingPartition_inv_pos hL hc false Q Qminus σ

/-- On two reveal-compatible spins, the normalized signed pair expectation is
increasing. The second field is compared in its reversed order. -/
theorem torusSignedJointWeight_expectation_le {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L))
    {ξ σ τ : Vertex L → Bool} (hσ : σ ∈ fixedEvenSpinSublattice R ξ)
    (hτ : τ ∈ fixedEvenSpinSublattice R ξ) (hστ : σ ≤ τ)
    (f : (Vertex L → Bool) × OrderDual (Vertex L → Bool) → ℝ)
    (hf : 0 ≤ f) (hf_mono : Monotone f) :
    fibreExpectation (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ f ≤
      fibreExpectation (torusSignedJointWeight hL c R Q Qplus Qminus ξ) τ f := by
  classical
  let w := torusSignedJointWeight hL c R Q Qplus Qminus ξ
  let P := fun η : Vertex L → Bool =>
    signedProductWeight (torusPlusDualIsingWeight hL c Q Qplus η)
      (torusMinusDualIsingWeight hL c Q Qminus η)
  have hRσ : ∀ x ∈ R, σ x = ξ x := fixedEvenSpinSublattice_mem.mp hσ
  have hRτ : ∀ x ∈ R, τ x = ξ x := fixedEvenSpinSublattice_mem.mp hτ
  have hmoment (η : Vertex L → Bool) (hη : ∀ x ∈ R, η x = ξ x)
      (g : (Vertex L → Bool) × OrderDual (Vertex L → Bool) → ℝ) :
      fibreMoment w η g = c ^ (spinEvenAgreements η).card * ∑ z, P η z * g z := by
    unfold fibreMoment P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [w, torusSignedJointWeight, if_pos hη]
    ring
  have hmass (η : Vertex L → Bool) (hη : ∀ x ∈ R, η x = ξ x) :
      fibreMass w η = c ^ (spinEvenAgreements η).card * ∑ z, P η z := by
    rw [fibreMass, hmoment η hη]
    simp only [Pi.one_apply, mul_one]
  have hZ (η : Vertex L → Bool) : 0 < ∑ z, P η z := by
    dsimp only [P]
    rw [sum_signedProductWeight]
    exact mul_pos (sum_torusPlusDualIsingWeight_pos hL hc Q Qplus η)
      (sum_torusMinusDualIsingWeight_pos hL hc Q Qminus η)
  have hk (η : Vertex L → Bool) : c ^ (spinEvenAgreements η).card ≠ 0 :=
    (pow_pos (lt_of_lt_of_le zero_lt_one hc) _).ne'
  have hexpect (η : Vertex L → Bool) (hη : ∀ x ∈ R, η x = ξ x)
      (g : (Vertex L → Bool) × OrderDual (Vertex L → Bool) → ℝ) :
      fibreExpectation w η g = (∑ z, P η z * g z) / (∑ z, P η z) := by
    rw [fibreExpectation, hmoment η hη g, hmass η hη]
    exact mul_div_mul_left _ _ (hk η)
  calc
    fibreExpectation w σ f = (∑ z, P σ z * f z) / (∑ z, P σ z) := hexpect σ hRσ f
    _ ≤ (∑ z, P τ z * f z) / (∑ z, P τ z) := by
      exact signedProductWeight_expectation_le
        (p := torusPlusDualIsingWeight hL c Q Qplus σ)
        (p' := torusPlusDualIsingWeight hL c Q Qplus τ)
        (m := torusMinusDualIsingWeight hL c Q Qminus σ)
        (m' := torusMinusDualIsingWeight hL c Q Qminus τ)
        (torusPlusDualIsingWeight_nonneg hL hc Q Qplus σ)
        (torusPlusDualIsingWeight_nonneg hL hc Q Qplus τ)
        (torusMinusDualIsingWeight_nonneg hL hc Q Qminus σ)
        (torusMinusDualIsingWeight_nonneg hL hc Q Qminus τ)
        (torusPlusDualIsingWeight_cross hL hc Q Qplus hστ)
        (torusMinusDualIsingWeight_reverse_cross hL hc Q Qminus hστ)
        hf hf_mono (hZ σ) (hZ τ)
    _ = fibreExpectation w τ f := (hexpect τ hRτ f).symm

lemma totalMass_torusSignedJointWeight_pos {L : ℕ} [NeZero L] (hL : Even L)
    {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool) :
    0 < totalMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) := by
  classical
  unfold totalMass
  apply Finset.sum_pos'
  · intro σ _
    exact fibreMass_nonneg (torusSignedJointWeight_nonneg hL hc R Q Qplus Qminus ξ) σ
  · refine ⟨ξ, Finset.mem_univ _, fibreMass_torusSignedJointWeight_pos_of_mem
      hL hc R Q Qplus Qminus ?_⟩
    exact fixedEvenSpinSublattice_mem.mpr fun _ _ => rfl

/-- Full generic FKG assembly for the canonical signed product weight. This is
an independently proved lower-layer theorem: it does not identify that weight
with the actual reveal-conditioned E8 law and is not Lemma 18.5. -/
theorem torusSignedJointWeight_normalizedMoment_mul_le {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool)
    (F G : TorusSignedState L → ℝ) (hF_mono : Monotone F) (hG_mono : Monotone G) :
    normalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) F *
        normalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ) G ≤
      normalizedMoment (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
        (fun z => F z * G z) := by
  apply normalizedMoment_mul_le_of_conditional_sublattice
    (torusSignedJointWeight_nonneg hL hc R Q Qplus Qminus ξ)
    (totalMass_torusSignedJointWeight_pos hL hc R Q Qplus Qminus ξ)
    (fixedEvenSpinSublattice R ξ)
    (fun _ hσ => fibreMass_torusSignedJointWeight_eq_zero_of_notMem hL c R Q Qplus Qminus hσ)
    (fun σ τ => by
      simp only [fibreMass_torusSignedJointWeight]
      exact torusFactorizedEvenSpinWeight_lattice hL c hc R Q Qplus Qminus ξ σ τ)
    (fun σ hσ f g hf hg hf_mono hg_mono =>
      torusSignedJointWeight_fibre_fkg hL hc R Q Qplus Qminus ξ σ hσ f g hf hg hf_mono hg_mono)
    (fun f hf hf_mono _ hσ _ hτ hστ =>
      torusSignedJointWeight_expectation_le hL hc R Q Qplus Qminus hσ hτ hστ f hf hf_mono)
    F G hF_mono hG_mono

end

end SquareIce.TorusLimit.DKKLMAuxiliary
