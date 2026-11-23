import SquareIce.Probability.FullPlaneWalk

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume

lemma measurable_currentForwardRate (x : Lattice) (i : Axis) :
    Measurable (fun ω : Environment => currentForwardRate ω x i) := by
  unfold currentForwardRate
  exact (measurable_const.add
    (Int.cast_continuous.measurable.comp (measurable_arrow i x))).div_const 2

lemma measurable_currentBackwardRate (x : Lattice) (i : Axis) :
    Measurable (fun ω : Environment => currentBackwardRate ω x i) := by
  unfold currentBackwardRate
  exact (measurable_const.sub
    (Int.cast_continuous.measurable.comp (measurable_arrow i (x - step i)))).div_const 2

lemma measurable_currentRate (x : Lattice) (c : Choice) :
    Measurable (fun ω : Environment => currentRate ω x c) := by
  rcases c with ⟨i, b⟩
  cases b
  · exact measurable_currentBackwardRate x i
  · exact measurable_currentForwardRate x i

lemma measurable_choiceWeight (x : Lattice) (c : Choice) :
    Measurable (fun ω : Environment => choiceWeight ω x c) := by
  exact ENNReal.measurable_ofReal.comp ((measurable_currentRate x c).div_const 2)

lemma measurable_choiceWeight_prod (c : Choice) :
    Measurable (fun q : Environment × Lattice => choiceWeight q.1 q.2 c) :=
  measurable_from_prod_countable_left (fun x => measurable_choiceWeight x c)

/-- The one-step outgoing law is measurable in the environment for each fixed vertex. -/
noncomputable def choiceMeasureKernel : Kernel (Environment × Lattice) Choice where
  toFun q := (choicePMF q.1 q.2).toMeasure
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [PMF.toMeasure_apply_fintype]
    apply Finset.measurable_sum
    intro c _hc
    by_cases hc : c ∈ s
    · simp only [hc, Set.indicator_of_mem, choicePMF_apply]
      change Measurable (fun q : Environment × Lattice => choiceWeight q.1 q.2 c)
      exact measurable_choiceWeight_prod c
    · simp [hc]

instance : IsMarkovKernel choiceMeasureKernel where
  isProbabilityMeasure q := by
    change IsProbabilityMeasure (choicePMF q.1 q.2).toMeasure
    infer_instance

lemma measurable_prefixState (start : Lattice) (k : ℕ) :
    Measurable (fun h : (i : Iic k) → Choice => prefixState start h) :=
  measurable_of_countable _

/-- The actual next-choice transition, with the environment retained as a measurable parameter. -/
noncomputable def nextChoiceJointKernel (start : Lattice) (k : ℕ) :
    Kernel (Environment × ((i : Iic k) → Choice)) Choice :=
  choiceMeasureKernel.comap (fun q => (q.1, prefixState start q.2))
    (measurable_fst.prodMk ((measurable_prefixState start k).comp measurable_snd))

instance (start : Lattice) (k : ℕ) : IsMarkovKernel (nextChoiceJointKernel start k) := by
  unfold nextChoiceJointKernel
  infer_instance

@[simp] lemma nextChoiceJointKernel_apply (ω : Environment) (start : Lattice) (k : ℕ)
    (h : (i : Iic k) → Choice) (A : Set Choice) :
    nextChoiceJointKernel start k (ω, h) A = nextChoiceKernel ω start k h A := rfl

end
end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume

/-- Initial outgoing choice, packaged as a measurable finite-prefix kernel. -/
noncomputable def initialChoiceKernel (start : Lattice) :
    Kernel Environment ((i : Iic 0) → Choice) :=
  (choiceMeasureKernel.comap (fun ω => (ω, start))
    (measurable_id.prodMk measurable_const)).map (MeasurableEquiv.piUnique (fun _ : Iic (0 : ℕ) => Choice)).symm

instance (start : Lattice) : IsMarkovKernel (initialChoiceKernel start) := by
  unfold initialChoiceKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp] lemma initialChoiceKernel_apply (ω : Environment) (start : Lattice) :
    initialChoiceKernel start ω =
      (choicePMF ω start).toMeasure.map (MeasurableEquiv.piUnique (fun _ : Iic (0 : ℕ) => Choice)).symm := by
  rw [initialChoiceKernel, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]
  rfl

/-- The measurable finite-horizon skeleton kernels, built by the same recursion
as `Kernel.partialTraj`, with the environment carried through every step. -/
noncomputable def finiteSkeletonKernel (start : Lattice) :
    (k : ℕ) → Kernel Environment ((i : Iic k) → Choice)
  | 0 => initialChoiceKernel start
  | k + 1 =>
      (finiteSkeletonKernel start k ⊗ₖ
        (nextChoiceJointKernel start k).map (piSingleton (X := fun _ : ℕ => Choice) k)).map (IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1))

instance finiteSkeletonKernel_isMarkov (start : Lattice) (k : ℕ) :
    IsMarkovKernel (finiteSkeletonKernel start k) := by
  induction k with
  | zero =>
      rw [finiteSkeletonKernel]
      infer_instance
  | succ k ih =>
      rw [finiteSkeletonKernel]
      letI := ih
      letI := Kernel.IsMarkovKernel.map (nextChoiceJointKernel start k)
        (piSingleton (X := fun _ : ℕ => Choice) k).measurable
      exact Kernel.IsMarkovKernel.map _ measurable_IicProdIoc

lemma compProd_nextChoiceJointKernel_apply (start : Lattice) (k : ℕ)
    (K : Kernel Environment ((i : Iic k) → Choice)) [IsSFiniteKernel K]
    (ω : Environment) :
    (K ⊗ₖ (nextChoiceJointKernel start k).map (piSingleton (X := fun _ : ℕ => Choice) k)) ω =
      K ω ⊗ₘ (nextChoiceKernel ω start k).map (piSingleton (X := fun _ : ℕ => Choice) k) := by
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  congr with h
  rw [Kernel.map_apply' (f := (piSingleton (X := fun _ : ℕ => Choice) k))
    (nextChoiceJointKernel start k) (by fun_prop) (ω, h) (hs.preimage (by fun_prop)),
    Kernel.map_apply' (f := (piSingleton (X := fun _ : ℕ => Choice) k))
    (nextChoiceKernel ω start k) (by fun_prop) h (hs.preimage (by fun_prop))]
  rfl

/-- For every frozen environment, the measurable finite kernel is exactly the
corresponding marginal of the previously constructed full-plane skeleton law. -/
theorem finiteSkeletonKernel_apply (ω : Environment) (start : Lattice) (k : ℕ) :
    finiteSkeletonKernel start k ω = (skeletonLaw ω start).map (frestrictLe k) := by
  induction k with
  | zero =>
      rw [finiteSkeletonKernel, initialChoiceKernel_apply,
        skeletonLaw_map_frestrictLe_zero]
  | succ k ih =>
      rw [finiteSkeletonKernel, Kernel.map_apply _ (by fun_prop),
        compProd_nextChoiceJointKernel_apply, ih, skeletonLaw_map_frestrictLe,
        Measure.compProd_eq_comp_prod]
      rw [Measure.map_comp _ _ (f := IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1))
        measurable_IicProdIoc,
        Measure.comp_assoc]
      conv_rhs => rw [skeletonLaw_map_frestrictLe]
      rw [← Kernel.map_comp, Kernel.partialTraj_succ_of_le
        (X := fun _ : ℕ => Choice) (κ := nextChoiceKernel ω start) (Nat.zero_le k)]

end
end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume

/-- Measurability of the full quenched skeleton law in the cylinder
σ-algebra.  Finite cylinders are handled by the explicit finite kernels;
no discrete measurable space is put on `Environment`. -/
lemma measurable_skeletonLaw (start : Lattice) :
    Measurable (fun ω : Environment => skeletonLaw ω start) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun t ht => Measurable (fun ω : Environment => skeletonLaw ω start t))
    (s := measurableCylinders (fun _ : ℕ => Choice))
    generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) (fun t ht => ?cylinder)
    (fun t mt ht => ?compl) (fun f disf mf hf => ?union)
  · obtain ⟨N, S, mS, t_eq⟩ : ∃ N S, MeasurableSet S ∧ t = cylinder (Iic N) S := by
      simpa [measurableCylinders_nat] using ht
    subst t
    have heq (ω : Environment) :
        skeletonLaw ω start (cylinder (Iic N) S) = finiteSkeletonKernel start N ω S := by
      rw [finiteSkeletonKernel_apply, Measure.map_apply (measurable_frestrictLe N) mS]
      rfl
    simp_rw [heq]
    exact Measure.measurable_measure.1 (finiteSkeletonKernel start N).measurable S mS
  · haveI (ω : Environment) := skeletonLaw_isProbability ω start
    simpa [measure_compl mt (measure_ne_top _ _)] using Measurable.const_sub ht _
  · simpa [measure_iUnion disf mf] using Measurable.tsum hf

/-- The actual full-plane skeleton law as a Markov kernel from the environment.
Its value at `ω` is definitionally the pre-existing `skeletonLaw ω start`. -/
noncomputable def skeletonKernel (start : Lattice) : Kernel Environment (ℕ → Choice) where
  toFun ω := skeletonLaw ω start
  measurable' := measurable_skeletonLaw start

instance (start : Lattice) : IsMarkovKernel (skeletonKernel start) where
  isProbabilityMeasure ω := skeletonLaw_isProbability ω start

@[simp] lemma skeletonKernel_apply (ω : Environment) (start : Lattice) :
    skeletonKernel start ω = skeletonLaw ω start := rfl

lemma skeletonKernel_map_frestrictLe (start : Lattice) (k : ℕ) :
    (skeletonKernel start).map (frestrictLe k) = finiteSkeletonKernel start k := by
  ext ω
  rw [Kernel.map_apply _ (measurable_frestrictLe k), finiteSkeletonKernel_apply]
  rfl

/-- A genuine annealed joint environment/full-path probability law for any
supplied stationary model.  Stationarity is not used to construct the measure;
`D.π` is exactly the environment marginal. -/
noncomputable def annealedSkeletonLaw (D : StationaryModel) (start : Lattice) :
    Measure (Environment × (ℕ → Choice)) := D.π ⊗ₘ skeletonKernel start

instance (D : StationaryModel) (start : Lattice) :
    IsProbabilityMeasure (annealedSkeletonLaw D start) := by
  unfold annealedSkeletonLaw
  infer_instance

@[simp] lemma fst_annealedSkeletonLaw (D : StationaryModel) (start : Lattice) :
    (annealedSkeletonLaw D start).fst = D.π := by
  exact Measure.fst_compProd D.π (skeletonKernel start)

@[simp] lemma snd_annealedSkeletonLaw (D : StationaryModel) (start : Lattice) :
    (annealedSkeletonLaw D start).snd = (skeletonKernel start) ∘ₘ D.π := by
  exact Measure.snd_compProd D.π (skeletonKernel start)

/-- Tonelli for the actual annealed environment/full-path law, with no
integrability hypothesis because the observable is `ℝ≥0∞`-valued. -/
theorem lintegral_annealedSkeletonLaw (D : StationaryModel) (start : Lattice)
    (F : Environment × (ℕ → Choice) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂annealedSkeletonLaw D start =
      ∫⁻ ω, ∫⁻ C, F (ω, C) ∂skeletonLaw ω start ∂D.π := by
  exact Measure.lintegral_compProd hF

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.finiteSkeletonKernel_apply
#print axioms SquareIce.FullPlaneWalk.measurable_skeletonLaw
#print axioms SquareIce.FullPlaneWalk.skeletonKernel
#print axioms SquareIce.FullPlaneWalk.annealedSkeletonLaw
#print axioms SquareIce.FullPlaneWalk.lintegral_annealedSkeletonLaw
