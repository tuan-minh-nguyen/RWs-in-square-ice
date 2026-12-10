import SquareIce.Probability.DCKMOStripLimit

/-!
# The spatial Markov property on the infinite strip

We condition on a fixed trace and on observations of the exterior.
In a finite rectangle, each observed exterior has exactly one
configuration for each admissible inner height. We pass the resulting
identity of joint probabilities to the strip law on finite windows
and then to all measurable exterior events.
This is the square-ice strip version of DCKMO Proposition 2.1
(DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set Topology
open SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOStripBoundary

private theorem heightTrace_joint_count {D U : Set (ℤ × ℤ)} (hDU : D ⊆ U) (B : Set D)
    (hsep : ∀ (x : D) (y : U), y.1 ∉ D → ColoringAdjacent x.1 y.1 → x ∈ B)
    {S : Set U} {f : U → ℤ}
    (hfixed : ∀ x : D, Set.inclusion hDU x ∈ S → x ∈ B)
    (ξ : D → ℤ) [Finite (heightsWithTrace B ξ)] [Nonempty (heightsWithTrace B ξ)]
    (F : (U → ℤ) → Prop)
    (hF : ∀ f g, (heightTraceExterior hDU B).domRestrict f =
      (heightTraceExterior hDU B).domRestrict g → (F f ↔ F g))
    (P : (D → ℤ) → Prop) :
    let Obs (g : U → ℤ) := (∀ x ∈ B, restrictToSubset hDU g x = ξ x) ∧ F g
    let H := heightsWithTrace S f
    (Nat.card {q : H // Obs q.1 ∧ P (restrictToSubset hDU q.1)} : ℝ) / (Nat.card H : ℝ) =
      finiteUniformMass (fun g : heightsWithTrace B ξ => P g.1) *
        ((Nat.card {q : H // Obs q.1} : ℝ) / (Nat.card H : ℝ)) := by
  classical
  intro Obs H
  let X := heightTraceExterior hDU B
  let A := {q : H // Obs q.1}
  let I := heightsWithTrace B ξ
  let C := {g : I // P g.1}
  let read (q : A) := restrictToSubset hDU q.1.1
  let τ (q : A) := X.domRestrict q.1.1
  let R := Set.range τ
  let t : A → R := Set.rangeFactorization τ
  have hobs (q : A) (g : H) (hg : X.domRestrict g.1 = τ q) : Obs g.1 := by
    refine ⟨fun x hx => ?_, (hF _ _ hg).mpr q.2.2⟩
    exact (congrFun hg ⟨Set.inclusion hDU x, Or.inr ⟨x, hx, rfl⟩⟩).trans (q.2.1 x hx)
  let k (z : R) : A := Classical.choose z.2
  have hk (z : R) : τ (k z) = z.1 := Classical.choose_spec z.2
  let outerFibre (z : R) : {q : A // t q = z} ≃ {q : H // X.domRestrict q.1 = τ (k z)} :=
    ⟨fun q => ⟨q.1.1, (congrArg Subtype.val q.2).trans (hk z).symm⟩,
      fun q => ⟨⟨q.1, hobs (k z) q.1 q.2⟩, Subtype.ext (q.2.trans (hk z))⟩,
      fun _ => rfl, fun _ => rfl⟩
  let innerFibre (z : R) : heightsWithTrace B (read (k z)) ≃ I :=
    ⟨fun g => ⟨g.1, g.2.1, g.2.2.1, fun x hx => (g.2.2.2 x hx).trans ((k z).2.1 x hx)⟩,
      fun g => ⟨g.1, g.2.1, g.2.2.1, fun x hx => (g.2.2.2 x hx).trans ((k z).2.1 x hx).symm⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e (z : R) : {q : A // t q = z} ≃ I :=
    (outerFibre z).trans ((heightTraceFibreEquiv hDU B hsep hfixed (k z).1).trans (innerFibre z))
  let E : A ≃ R × I := (Equiv.sigmaFiberEquiv t).symm.trans (Equiv.sigmaEquivProdOfEquiv e)
  let eC : {q : A // P (read q)} ≃ {q : R × I // P q.2.1} :=
    E.subtypeEquiv (fun _ => Iff.rfl)
  have EC : {q : H // Obs q.1 ∧ P (restrictToSubset hDU q.1)} ≃ R × C :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun q : H => Obs q.1)
      (fun q => P (restrictToSubset hDU q.1))).symm.trans <|
      eC.trans
        ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hI : (Nat.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := I)).ne'
  change _ = ((Nat.card C : ℝ) / Nat.card I) * ((Nat.card A : ℝ) / Nat.card H)
  rw [Nat.card_congr EC, Nat.card_congr E, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    div_mul_div_comm, ← mul_assoc, mul_comm (Nat.card I : ℝ) (Nat.card H : ℝ),
    mul_div_mul_right _ _ hI, mul_comm (Nat.card R : ℝ) (Nat.card C : ℝ)]

private theorem referenceStripProbability_trace_joint_real {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {D : Set (ℤ × ℤ)} {l r u v : ℤ} (hl : l < u) (hr : v < r)
    (hD : D ⊆ stripRectangle u v n) (B : Set D)
    (hsep : ∀ (x : D) (y : stripFaces n), y.1 ∉ D → ColoringAdjacent x.1 y.1 → x ∈ B)
    (hrows : ∀ x : D, x.1 ∈ stripBoundary n → x ∈ B)
    (ξ : D → ℤ) [Finite (heightsWithTrace B ξ)] [Nonempty (heightsWithTrace B ξ)]
    (F : (stripRectangle u v n → ℤ) → Prop)
    (hF : ∀ f g, (heightTraceExterior hD B).domRestrict f =
      (heightTraceExterior hD B).domRestrict g → (F f ↔ F g))
    (P : (D → ℤ) → Prop) :
    let μ : Measure (StripHeights ref) := referenceStripProbability href hpar hbound l r
    let Obs (g : stripRectangle u v n → ℤ) := (∀ x ∈ B, restrictToSubset hD g x = ξ x) ∧ F g
    μ.real {h | Obs (restrictToStripRectangle h.1) ∧ P (restrictToSubset hD (restrictToStripRectangle h.1))} =
      finiteUniformMass (fun g : heightsWithTrace B ξ => P g.1) *
        μ.real {h | Obs (restrictToStripRectangle h.1)} := by
  intro μ Obs
  rw [referenceStripProbability_window href hpar hbound hl.le hr.le
      (fun g => Obs g ∧ P (restrictToSubset hD g)),
    referenceStripProbability_window href hpar hbound hl.le hr.le Obs]
  let hW := stripRectangle_subset n hl.le hr.le
  let i := Set.inclusion hW
  let U := stripRectangle l r n
  let hDU : D ⊆ U := hD.trans hW
  let S := stripRectangleBoundary l r n
  have hfixed (x : D) (hx : Set.inclusion hDU x ∈ S) : x ∈ B := by
    rcases hx with hx | hx
    · exact hrows x hx
    · obtain ⟨hxlo, hxhi⟩ := (hD x.2).1
      change x.1.1 = l ∨ x.1.1 = r at hx
      rcases hx with h | h <;> omega
  have hFo (f g : U → ℤ) (he : (heightTraceExterior hDU B).domRestrict f =
      (heightTraceExterior hDU B).domRestrict g) : F (f ∘ i) ↔ F (g ∘ i) := by
    apply hF
    funext x
    have hx : i x.1 ∈ heightTraceExterior hDU B := by
      rcases x.2 with hx | ⟨y, hy, hy'⟩
      · exact Or.inl hx
      · exact Or.inr ⟨y, hy, congrArg i hy'⟩
    exact congrFun he ⟨i x.1, hx⟩
  exact heightTrace_joint_count hDU B
    (fun x y hy hxy => hsep x (Set.inclusion (stripRectangle_subset_stripFaces l r n) y) hy hxy)
    (f := restrictToStripRectangle ref) hfixed ξ (fun f => F (f ∘ i)) hFo P

/-- In the strip limit, conditioning on an arbitrary finite-window
observation of the exterior together with the fixed trace gives the
uniform interior law. The joint identity also covers observations
of zero probability. -/
theorem referenceStripProbability_limit_trace_joint_real {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {D : Set (ℤ × ℤ)} {u v : ℤ} (hD : D ⊆ stripRectangle u v n) (B : Set D)
    (hsep : ∀ (x : D) (y : stripFaces n), y.1 ∉ D → ColoringAdjacent x.1 y.1 → x ∈ B)
    (hrows : ∀ x : D, x.1 ∈ stripBoundary n → x ∈ B)
    (ξ : D → ℤ) [Finite (heightsWithTrace B ξ)] [Nonempty (heightsWithTrace B ξ)]
    (F : (stripRectangle u v n → ℤ) → Prop)
    (hF : ∀ f g, (heightTraceExterior hD B).domRestrict f =
      (heightTraceExterior hD B).domRestrict g → (F f ↔ F g))
    (P : (D → ℤ) → Prop) :
    let μ : Measure (StripHeights ref) := ν
    let Obs (g : stripRectangle u v n → ℤ) := (∀ x ∈ B, restrictToSubset hD g x = ξ x) ∧ F g
    μ.real {h | Obs (restrictToStripRectangle h.1) ∧ P (restrictToSubset hD (restrictToStripRectangle h.1))} =
      finiteUniformMass (fun g : heightsWithTrace B ξ => P g.1) *
        μ.real {h | Obs (restrictToStripRectangle h.1)} := by
  intro μ Obs
  let Joint (g : stripRectangle u v n → ℤ) := Obs g ∧ P (restrictToSubset hD g)
  let law (j : ℕ) : ProbabilityMeasure (StripHeights ref) :=
    referenceStripProbability href hpar hbound (-(φ j : ℤ)) (φ j : ℤ)
  let p := finiteUniformMass (fun g : heightsWithTrace B ξ => P g.1)
  let mass (j : ℕ) (E : (stripRectangle u v n → ℤ) → Prop) :=
    (law j : Measure (StripHeights ref)).real {h | E (restrictToStripRectangle h.1)}
  have ht (E : (stripRectangle u v n → ℤ) → Prop) :
      Tendsto (fun j => mass j E) atTop (𝓝 (μ.real {h | E (restrictToStripRectangle h.1)})) := by
    have h := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hν (isClopen_strip_window E)
    simpa only [mass, law, μ, Function.comp_def, measureReal_def,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
      using (NNReal.continuous_coe.tendsto _).comp h
  have heq : (fun j => p * mass j Obs) =ᶠ[atTop] (fun j => mass j Joint) := by
    filter_upwards [eventually_ge_atTop (u.natAbs + v.natAbs + 1)] with j hj
    have hφj : j ≤ φ j := hφ.id_le j
    have hl : -(φ j : ℤ) < u := by omega
    have hr : v < (φ j : ℤ) := by omega
    exact (referenceStripProbability_trace_joint_real href hpar hbound hl hr hD B hsep hrows ξ F hF P).symm
  exact tendsto_nhds_unique (ht Joint) (((tendsto_const_nhds (x := p)).mul (ht Obs)).congr' heq)

/-- The spatial Markov identity for arbitrary measurable observations
of the exterior and retained boundary of a finite region of the strip.
At positive conditioning probability, division gives the exact uniform
conditional law. -/
theorem referenceStripProbability_limit_spatialMarkov {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {D : Set (ℤ × ℤ)} {u v : ℤ} (hD : D ⊆ stripRectangle u v n) (B : Set D)
    (hsep : ∀ (x : D) (y : stripFaces n), y.1 ∉ D → ColoringAdjacent x.1 y.1 → x ∈ B)
    (hrows : ∀ x : D, x.1 ∈ stripBoundary n → x ∈ B)
    (ξ : D → ℤ) [Finite (heightsWithTrace B ξ)] [Nonempty (heightsWithTrace B ξ)]
    (P : (D → ℤ) → Prop) :
    let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
    let X := heightTraceExterior hDS B
    ∀ F : Set (X → ℤ), MeasurableSet F →
      let μ : Measure (StripHeights ref) := ν
      let Obs := {h : StripHeights ref | (∀ x ∈ B, restrictToSubset hDS h.1 x = ξ x) ∧
        X.domRestrict h.1 ∈ F}
      μ.real (Obs ∩ {h | P (restrictToSubset hDS h.1)}) =
        finiteUniformMass (fun g : heightsWithTrace B ξ => P g.1) * μ.real Obs := by
  classical
  intro hDS X F hF μ Obs
  let p := finiteUniformMass (fun g : heightsWithTrace B ξ => P g.1)
  have hp : 0 ≤ p := by unfold p finiteUniformMass; positivity
  let out (h : StripHeights ref) := X.domRestrict h.1
  have hout : Measurable out := measurable_pi_lambda _ (fun x =>
    ((continuous_apply x.1).comp continuous_subtype_val).measurable)
  let Trace := {h : StripHeights ref | ∀ x ∈ B, restrictToSubset hDS h.1 x = ξ x}
  let Inside := {h : StripHeights ref | P (restrictToSubset hDS h.1)}
  let η := (μ.restrict (Trace ∩ Inside)).map out
  let ρ := ENNReal.ofReal p • (μ.restrict Trace).map out
  let _ : IsFiniteMeasure η := by dsimp [η, μ]; infer_instance
  let _ : IsFiniteMeasure ρ := by
    exact Measure.smul_finite ((μ.restrict Trace).map out) ENNReal.ofReal_ne_top
  let marginals (J : Finset X) := η.map J.restrict
  have hprojective : IsProjectiveLimit ρ marginals := by
    intro J
    apply Measure.ext
    intro A hA
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have hJ : Measurable (J.restrict : (X → ℤ) → J → ℤ) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply j.1)
    dsimp only [marginals, η, ρ]
    rw [Measure.map_smul, Measure.smul_apply, Measure.map_apply hJ hA, Measure.map_apply hJ hA,
      Measure.map_apply hout (hJ hA), Measure.map_apply hout (hJ hA),
      Measure.restrict_apply (hout (hJ hA)), Measure.restrict_apply (hout (hJ hA))]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal_mul p _ hp]
    let T := ∑ x ∈ J, x.1.1.1.natAbs
    let N := u.natAbs + v.natAbs + T
    have hw := stripRectangle_subset n (l := -(N : ℤ)) (a := u) (b := v) (r := N)
      (by dsimp [N]; omega) (by dsimp [N]; omega)
    let hDn := hD.trans hw
    have hside (j : J) : j.1.1.1.1 ∈ Set.Icc (-(N : ℤ)) N := by
      have hj : j.1.1.1.1.natAbs ≤ T :=
        Finset.single_le_sum (f := fun x : X => x.1.1.1.natAbs) (fun _ _ => Nat.zero_le _) j.2
      have hm : j.1.1.1.1.natAbs ≤ N := by dsimp [N]; omega
      apply abs_le.mp
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hm
    let seen (j : J) : stripRectangle (-(N : ℤ)) N n := ⟨j.1.1.1, hside j, j.1.1.2.2⟩
    let E (f : stripRectangle (-(N : ℤ)) N n → ℤ) := (fun j : J => f (seen j)) ∈ A
    have hE (f g : stripRectangle (-(N : ℤ)) N n → ℤ) (he :
        (heightTraceExterior hDn B).domRestrict f = (heightTraceExterior hDn B).domRestrict g) :
        E f ↔ E g := by
      suffices (fun j : J => f (seen j)) = (fun j : J => g (seen j)) by simp only [E, this]
      funext j
      have hj : seen j ∈ heightTraceExterior hDn B := by
        rcases j.1.2 with hj | ⟨x, hx, hx'⟩
        · exact Or.inl hj
        · exact Or.inr ⟨x, hx, Subtype.ext (congrArg (fun z : stripFaces n => z.1) hx')⟩
      exact congrFun he ⟨seen j, hj⟩
    have h := referenceStripProbability_limit_trace_joint_real href hpar hbound hφ hν
      hDn B hsep hrows ξ E hE P
    change _ = _ at h
    have hagree (w : StripHeights ref) : w ∈ out ⁻¹' (J.restrict ⁻¹' A) ↔
        E (restrictToStripRectangle w.1) := Iff.rfl
    have hLeft : out ⁻¹' (J.restrict ⁻¹' A) ∩ Trace =
        {w : StripHeights ref | (∀ x ∈ B, restrictToSubset hDn
          (restrictToStripRectangle w.1) x = ξ x) ∧ E (restrictToStripRectangle w.1)} := by
      ext w
      exact and_comm.trans (and_congr_right fun _ => hagree w)
    have hRight : out ⁻¹' (J.restrict ⁻¹' A) ∩ (Trace ∩ Inside) =
        {w : StripHeights ref | ((∀ x ∈ B, restrictToSubset hDn
          (restrictToStripRectangle w.1) x = ξ x) ∧ E (restrictToStripRectangle w.1)) ∧
          P (restrictToSubset hDn (restrictToStripRectangle w.1))} := by
      rw [← Set.inter_assoc, hLeft]
      rfl
    rw [hLeft, hRight]
    exact h.symm
  have hμ : IsProjectiveLimit η marginals := fun _ => rfl
  have hmeas := congrArg (fun μ : Measure (X → ℤ) => (μ F).toReal) (hμ.unique hprojective)
  dsimp only [η, ρ] at hmeas
  rw [Measure.smul_apply, Measure.map_apply hout hF, Measure.map_apply hout hF,
    Measure.restrict_apply (hout hF), Measure.restrict_apply (hout hF)] at hmeas
  simp only [smul_eq_mul, ENNReal.toReal_ofReal_mul p _ hp] at hmeas
  change (μ (Obs ∩ Inside)).toReal = p * (μ Obs).toReal
  rw [show Obs = out ⁻¹' F ∩ Trace from Set.inter_comm _ _, Set.inter_assoc]
  exact hmeas

end SquareIce.DCKMOStripBoundary
