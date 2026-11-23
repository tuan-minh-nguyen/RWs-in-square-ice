import SquareIce.WalkSymmetry.Transpose

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open SquareIce Environment TorusLimit

/-- Pushforward of a measure–kernel composition when both coordinates are
transported and the kernels satisfy the corresponding conjugation identity. -/
lemma map_compProd_of_maps {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    (κ' : Kernel γ δ) [IsSFiniteKernel κ']
    (e : α → γ) (f : β → δ) (he : Measurable e) (hf : Measurable f)
    (hκ : ∀ a, (κ a).map f = κ' (e a)) :
    (μ ⊗ₘ κ).map (Prod.map e f) = (μ.map e) ⊗ₘ κ' := by
  ext s hs
  rw [Measure.map_apply (he.prodMap hf) hs,
    Measure.compProd_apply (hs.preimage (he.prodMap hf)),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) he]
  apply lintegral_congr
  intro a
  rw [← hκ a, Measure.map_apply hf]
  · congr 1
  · exact hs.preimage (measurable_const.prodMk measurable_id)

/-- The one-vertex outgoing law is transported by directed-choice
transposition. -/
theorem choicePMF_toMeasure_transpose (ω : Environment) (start : Lattice) :
    Measure.map transposeChoice (choicePMF ω start).toMeasure =
      (choicePMF (transposeEnvironment ω) (swapPoint start)).toMeasure := by
  apply Measure.ext_of_singleton
  intro c
  rw [Measure.map_apply measurable_transposeChoice (measurableSet_singleton c)]
  have hpre : transposeChoice ⁻¹' {c} = {transposeChoice c} := by
    ext d
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h, transposeChoice_transposeChoice]
    · intro h
      rw [h, transposeChoice_transposeChoice]
  rw [hpre,
    (choicePMF ω start).toMeasure_apply_singleton (transposeChoice c)
      (measurableSet_singleton _),
    (choicePMF (transposeEnvironment ω) (swapPoint start)).toMeasure_apply_singleton c
      (measurableSet_singleton _)]
  simp only [choicePMF_apply]
  have h := currentRate_transpose ω start (transposeChoice c)
  simpa only [transposeChoice_transposeChoice] using
    congrArg (fun r : ℝ => ENNReal.ofReal (r / 2)) h.symm

/-- The next-choice kernel is transported with its entire finite history. -/
theorem nextChoiceKernel_transpose (ω : Environment) (start : Lattice) (k : ℕ)
    (h : (i : Iic k) → Choice) :
    Measure.map transposeChoice (nextChoiceKernel ω start k h) =
      nextChoiceKernel (transposeEnvironment ω) (swapPoint start) k
        (transposePrefix h) := by
  change Measure.map transposeChoice (choicePMF ω (prefixState start h)).toMeasure =
    (choicePMF (transposeEnvironment ω)
      (prefixState (swapPoint start) (transposePrefix h))).toMeasure
  rw [choicePMF_toMeasure_transpose, prefixState_transpose]

/-- Transposition of the one-coordinate suffix immediately following time `k`. -/
def transposeSuffix (k : ℕ) (h : (i : Ioc k (k + 1)) → Choice) :
    (i : Ioc k (k + 1)) → Choice := fun i => transposeChoice (h i)

lemma measurable_transposeSuffix (k : ℕ) : Measurable (@transposeSuffix k) :=
  measurable_of_countable _

@[simp] lemma transposeSuffix_piSingleton (k : ℕ) (c : Choice) :
    transposeSuffix k (piSingleton (X := fun _ : ℕ => Choice) k c) =
      piSingleton (X := fun _ : ℕ => Choice) k (transposeChoice c) := by
  funext i
  rcases i with ⟨j, hj⟩
  have hjk : j = k + 1 := by
    simp only [Finset.mem_Ioc] at hj
    omega
  subst j
  rfl

@[simp] lemma transposePrefix_piUnique (c : Choice) :
    transposePrefix ((MeasurableEquiv.piUnique
      (fun _ : Iic (0 : ℕ) => Choice)).symm c) =
      (MeasurableEquiv.piUnique (fun _ : Iic (0 : ℕ) => Choice)).symm
        (transposeChoice c) := by
  funext i
  rcases i with ⟨j, hj⟩
  have hj0 : j = 0 := by simp at hj; exact hj
  subst j
  rfl

/-- The outgoing kernel viewed on the one-coordinate suffix is transported in
exactly the form required by `map_compProd_of_maps`. -/
theorem nextChoiceSuffix_transpose (ω : Environment) (start : Lattice) (k : ℕ)
    (h : (i : Iic k) → Choice) :
    Measure.map (transposeSuffix k)
        (((nextChoiceKernel ω start k).map
          (piSingleton (X := fun _ : ℕ => Choice) k)) h) =
      (((nextChoiceKernel (transposeEnvironment ω) (swapPoint start) k).map
        (piSingleton (X := fun _ : ℕ => Choice) k)) (transposePrefix h)) := by
  rw [Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop)]
  change Measure.map (transposeSuffix k)
      (Measure.map (piSingleton (X := fun _ : ℕ => Choice) k)
        (nextChoiceKernel ω start k h)) =
    Measure.map (piSingleton (X := fun _ : ℕ => Choice) k)
      (nextChoiceKernel (transposeEnvironment ω) (swapPoint start) k
        (transposePrefix h))
  rw [← nextChoiceKernel_transpose]
  rw [Measure.map_map (measurable_transposeSuffix k) (by fun_prop),
    Measure.map_map (by fun_prop) measurable_transposeChoice]
  apply congrArg (fun F => Measure.map F (nextChoiceKernel ω start k h))
  funext c
  exact transposeSuffix_piSingleton k c

@[simp] lemma transposePrefix_IicProdIoc (k : ℕ)
    (q : ((i : Iic k) → Choice) × ((i : Ioc k (k + 1)) → Choice)) :
    transposePrefix (IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1) q) =
      IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1)
        (transposePrefix q.1, transposeSuffix k q.2) := by
  funext i
  by_cases hi : i.1 ≤ k <;>
    simp [transposePrefix, transposeSuffix, _root_.IicProdIoc, hi]

/-- One-step finite-marginal recursion for the actual skeleton law. -/
theorem skeletonLaw_frestrictLe_succ (ω : Environment) (start : Lattice) (k : ℕ) :
    (skeletonLaw ω start).map (frestrictLe (k + 1)) =
      (((skeletonLaw ω start).map (frestrictLe k)) ⊗ₘ
        (nextChoiceKernel ω start k).map
          (piSingleton (X := fun _ : ℕ => Choice) k)).map
        (IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1)) := by
  rw [skeletonLaw_map_frestrictLe, Measure.compProd_eq_comp_prod,
    Measure.map_comp _ _ (f := IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1))
      measurable_IicProdIoc]
  conv_rhs => rw [skeletonLaw_map_frestrictLe]
  rw [Measure.comp_assoc]
  rw [← Kernel.map_comp, Kernel.partialTraj_succ_of_le
    (X := fun _ : ℕ => Choice) (κ := nextChoiceKernel ω start) (Nat.zero_le k)]

/-- Every finite marginal of the actual infinite outgoing skeleton transports
by transposition. The induction carries the whole history-dependent kernel. -/
theorem skeletonLaw_map_frestrictLe_transpose (ω : Environment) (start : Lattice) :
    ∀ k : ℕ,
      ((skeletonLaw ω start).map (frestrictLe k)).map transposePrefix =
        (skeletonLaw (transposeEnvironment ω) (swapPoint start)).map (frestrictLe k) := by
  intro k
  induction k with
  | zero =>
      rw [skeletonLaw_map_frestrictLe_zero, skeletonLaw_map_frestrictLe_zero,
        ← choicePMF_toMeasure_transpose]
      rw [Measure.map_map (measurable_transposePrefix 0) (by fun_prop),
        Measure.map_map (by fun_prop) measurable_transposeChoice]
      apply congrArg (fun F : Choice → ((i : Iic (0 : ℕ)) → Choice) =>
        Measure.map F (choicePMF ω start).toMeasure)
      funext c
      exact transposePrefix_piUnique c
  | succ k ih =>
      let μ := (skeletonLaw ω start).map (frestrictLe k)
      let ν := (skeletonLaw (transposeEnvironment ω) (swapPoint start)).map (frestrictLe k)
      let κ := (nextChoiceKernel ω start k).map
        (piSingleton (X := fun _ : ℕ => Choice) k)
      let κ' := (nextChoiceKernel (transposeEnvironment ω) (swapPoint start) k).map
        (piSingleton (X := fun _ : ℕ => Choice) k)
      have hμ : μ.map transposePrefix = ν := by simpa [μ, ν] using ih
      have hκnext (h : (i : Iic k) → Choice) :
          (κ h).map (transposeSuffix k) = κ' (transposePrefix h) := by
        simpa [κ, κ'] using nextChoiceSuffix_transpose ω start k h
      have htransport :
          (μ ⊗ₘ κ).map (Prod.map transposePrefix (transposeSuffix k)) = ν ⊗ₘ κ' := by
        calc
          _ = (μ.map transposePrefix) ⊗ₘ κ' :=
            map_compProd_of_maps μ κ κ' transposePrefix (transposeSuffix k)
              (measurable_transposePrefix k) (measurable_transposeSuffix k) hκnext
          _ = _ := by rw [hμ]
      rw [skeletonLaw_frestrictLe_succ ω start k,
        skeletonLaw_frestrictLe_succ (transposeEnvironment ω) (swapPoint start) k]
      change Measure.map transposePrefix
          (((μ ⊗ₘ κ).map (IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1)))) =
        (ν ⊗ₘ κ').map (IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1))
      calc
        _ = (μ ⊗ₘ κ).map (transposePrefix ∘
            IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1)) :=
          Measure.map_map (measurable_transposePrefix (k + 1)) measurable_IicProdIoc
        _ = (μ ⊗ₘ κ).map (IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1) ∘
              Prod.map transposePrefix (transposeSuffix k)) := by
          apply congrArg (fun F => Measure.map F (μ ⊗ₘ κ))
          funext q
          exact transposePrefix_IicProdIoc k q
        _ = ((μ ⊗ₘ κ).map (Prod.map transposePrefix (transposeSuffix k))).map
            (IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1)) :=
          (Measure.map_map (μ := μ ⊗ₘ κ) measurable_IicProdIoc
            ((measurable_transposePrefix k).prodMap (measurable_transposeSuffix k))).symm
        _ = (ν ⊗ₘ κ').map
            (IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1)) := by rw [htransport]

/-- The full quenched outgoing-choice law transports under transposition. -/
theorem skeletonLaw_transpose (ω : Environment) (start : Lattice) :
    Measure.map transposePath (skeletonLaw ω start) =
      skeletonLaw (transposeEnvironment ω) (swapPoint start) := by
  have hmarg (k : ℕ) :
      ((skeletonLaw ω start).map transposePath).map (frestrictLe k) =
        (skeletonLaw (transposeEnvironment ω) (swapPoint start)).map (frestrictLe k) := by
    calc
      _ = (skeletonLaw ω start).map (frestrictLe k ∘ transposePath) :=
        Measure.map_map (measurable_frestrictLe k) measurable_transposePath
      _ = (skeletonLaw ω start).map (transposePrefix ∘ frestrictLe k) := by
        congr 1
      _ = ((skeletonLaw ω start).map (frestrictLe k)).map transposePrefix :=
        (Measure.map_map (measurable_transposePrefix k) (measurable_frestrictLe k)).symm
      _ = _ := skeletonLaw_map_frestrictLe_transpose ω start k
  letI : IsProbabilityMeasure (Measure.map transposePath (skeletonLaw ω start)) :=
    Measure.isProbabilityMeasure_map measurable_transposePath.aemeasurable
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℕ => Choice))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro s hs
    obtain ⟨N, S, hS, rfl⟩ : ∃ N S, MeasurableSet S ∧ s = cylinder (Iic N) S := by
      simpa [measurableCylinders_nat] using hs
    change Measure.map transposePath (skeletonLaw ω start) (cylinder (Iic N) S) =
      skeletonLaw (transposeEnvironment ω) (swapPoint start) (cylinder (Iic N) S)
    rw [show cylinder (α := fun _ : ℕ => Choice) (Iic N) S =
        (frestrictLe (π := fun _ : ℕ => Choice) N) ⁻¹' S from rfl,
      ← Measure.map_apply (measurable_frestrictLe N) hS,
      ← Measure.map_apply (measurable_frestrictLe N) hS]
    exact congrArg (fun μ => μ S) (hmarg N)
  · simp

/-- The independent clock and transposed skeleton have the expected joint law. -/
theorem jointClockSkeletonLaw_transpose (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    Measure.map (Prod.map id transposePath) (jointClockSkeletonLaw ω start t ht) =
      jointClockSkeletonLaw (transposeEnvironment ω) (swapPoint start) t ht := by
  unfold jointClockSkeletonLaw
  rw [← Measure.map_prod_map (ProbabilityTheory.poissonMeasure (clockRate t ht))
    (skeletonLaw ω start) measurable_id measurable_transposePath, Measure.map_id,
    skeletonLaw_transpose]

/-- The actual time-displacement law transports under transposition. The
starting point, the outgoing skeleton and the Poisson-subordinated index are
all transformed simultaneously; the clock itself is unchanged. -/
theorem timeDisplacementLaw_transpose (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    Measure.map swapPoint (timeDisplacementLaw ω start t ht) =
      timeDisplacementLaw (transposeEnvironment ω) (swapPoint start) t ht := by
  unfold timeDisplacementLaw
  rw [Measure.map_map measurable_swapPoint (measurable_subordinatedDisplacement start)]
  have hfun :
      swapPoint ∘ (fun q : ℕ × (ℕ → Choice) => displacement start q.2 q.1) =
        (fun q : ℕ × (ℕ → Choice) => displacement (swapPoint start) q.2 q.1) ∘
          Prod.map id transposePath := by
    funext q
    exact (displacement_transposePath start q.2 q.1).symm
  rw [hfun, ← Measure.map_map (measurable_subordinatedDisplacement (swapPoint start))
    (measurable_id.prodMap measurable_transposePath), jointClockSkeletonLaw_transpose]

end
end SquareIce.FullPlaneWalk
