import SquareIce.Probability.RaySpinkaSymmetricQuadRSW

/-!
# Executable symmetric-quad client

A three-vertex homomorphism model with nonconstant two-edge paths checks the
actual Hom constraints, admissibility, level-two reflection and crossing
transport. The one-point quad also supplies an executable complementary pair,
so the general half-bound is used rather than merely restated.
-/

open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.SymmetricQuad.Client

open SquareIce.RaySpinka.HeightRSW

noncomputable section

/-- A three-vertex path with finite boundary sets. Endpoints have even values
`0,2`; the middle has odd values `-1,1,3`. -/
def threeModel : FiniteHomModel (Fin 3) where
  Adj v w :=
    (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨
      (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 1)
  frozen := Finset.univ
  κ v := if v = 0 ∨ v = 2 then {0, 2} else {-1, 1, 3}

lemma threeModel_kappa_finite (v : Fin 3) : (threeModel.κ v).Finite := by
  by_cases hv : v = 0 ∨ v = 2 <;> simp [threeModel, hv]

local instance threeModel_finiteKappa (v : Fin 3) : Finite (threeModel.κ v) :=
  (threeModel_kappa_finite v).to_subtype

local instance threeModel_finiteHom : Finite (Hom threeModel) :=
  FiniteHomModel.finiteOfAllFrozen threeModel (fun v => Finset.mem_univ v)

/-- The admissible configuration `0,1,2`. -/
def baseHom : Hom threeModel where
  val v := v.val
  property := by
    constructor
    · intro v w hvw
      fin_cases v <;> fin_cases w <;> simp_all [threeModel]
    · intro v hv
      fin_cases v <;> simp_all [threeModel]

local instance threeModel_nonemptyHom : Nonempty (Hom threeModel) := ⟨baseHom⟩

@[simp] lemma swap02_middle : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by
  apply Equiv.swap_apply_of_ne_of_ne <;> decide

/-- Swap the two endpoints and reflect heights about level two. -/
def threeSymmetry : HomSymmetry threeModel where
  e := Equiv.swap 0 2
  level := 2
  adj := by
    intro v w
    fin_cases v <;> fin_cases w <;> simp [threeModel]
  mem_frozen := by intro v; simp [threeModel]
  kappa := by
    intro v
    fin_cases v <;> ext x <;> simp [threeModel] <;> omega

/-- A one-point quad on the middle vertex. -/
def pointQuad : Quad (Fin 3) where
  D := Set.univ
  ab := {1}
  cd := {1}
  bc := {1}
  da := {1}
  horizontalRel := threeModel.Adj
  verticalRel := threeModel.Adj

lemma pointQuad_image_D : threeSymmetry.e '' pointQuad.D = pointQuad.D := by
  ext x
  constructor
  · intro hx
    trivial
  · intro hx
    exact ⟨threeSymmetry.e.symm x, Set.mem_univ _, threeSymmetry.e.apply_symm_apply x⟩

lemma pointQuad_image_bc : threeSymmetry.e '' pointQuad.bc = pointQuad.ab := by
  ext x
  fin_cases x <;> simp [pointQuad, threeSymmetry]

lemma pointQuad_image_da : threeSymmetry.e '' pointQuad.da = pointQuad.cd := by
  ext x
  fin_cases x <;> simp [pointQuad, threeSymmetry]

lemma pointQuad_targetRelation :
    threeSymmetry.targetRelation pointQuad.verticalRel = pointQuad.horizontalRel := by
  funext x y
  apply propext
  change threeModel.Adj (threeSymmetry.e.symm x) (threeSymmetry.e.symm y) ↔
    threeModel.Adj x y
  have h := threeSymmetry.adj (threeSymmetry.e.symm x) (threeSymmetry.e.symm y)
  simpa only [Equiv.apply_symm_apply] using h.symm

lemma mem_horizontal_point (h : Hom threeModel) :
    h ∈ horizontalGe (M := threeModel) pointQuad 1 ↔ 1 ≤ h.1 1 := by
  change Crossing Set.univ {1} {1} threeModel.Adj (fun z => 1 ≤ h.1 z) ↔ _
  constructor
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    have hh := hmem (γ.head hne) (List.head_mem hne)
    have heq : γ.head hne = 1 := by simpa using hhead
    rw [heq] at hh
    exact hh.2
  · intro hh
    refine ⟨[1], by simp, by simp, by simp, ?_, by simp⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    exact ⟨Set.mem_univ _, hh⟩

lemma mem_vertical_point (h : Hom threeModel) (m : ℤ) :
    h ∈ verticalLe (M := threeModel) pointQuad m ↔ h.1 1 ≤ m := by
  change Crossing Set.univ {1} {1} threeModel.Adj (fun z => h.1 z ≤ m) ↔ _
  constructor
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    have hh := hmem (γ.head hne) (List.head_mem hne)
    have heq : γ.head hne = 1 := by simpa using hhead
    rw [heq] at hh
    exact hh.2
  · intro hh
    refine ⟨[1], by simp, by simp, by simp, ?_, by simp⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    exact ⟨Set.mem_univ _, hh⟩

/-- For this client, planar blocking is simply integer trichotomy at the
middle point. The general theorem still keeps the planar equality explicit. -/
lemma pointQuad_dual :
    horizontalGe (M := threeModel) pointQuad 1 =
      (verticalLe (M := threeModel) pointQuad 0)ᶜ := by
  ext h
  simp only [Set.mem_compl_iff, mem_horizontal_point, mem_vertical_point]
  omega

/-- The actual normalized uniform Hom law satisfies the symmetric-quad lower
bound; no probability input or special estimate is postulated. -/
theorem threeVertex_half_le_horizontal :
    (1 / 2 : ℝ) ≤ (FiniteHomModel.uniformMeasure threeModel).real
      (horizontalGe (M := threeModel) pointQuad 1) :=
  one_half_le_horizontal_of_levelTwo_reflection threeModel threeSymmetry pointQuad
    rfl pointQuad_image_D pointQuad_image_bc pointQuad_image_da
    pointQuad_targetRelation pointQuad_dual

/-- The uniform three-vertex law has total real mass one. -/
theorem threeVertex_uniform_real_univ :
    (FiniteHomModel.uniformMeasure threeModel).real Set.univ = 1 := by
  simp [Measure.real]

/-- The explicit `0,1,2` configuration has a genuine two-edge crossing with
height at most two. -/
theorem baseHom_twoEdgeCrossing :
    baseHom ∈ HeightCrossing (M := threeModel) Set.univ {0} {2}
      threeModel.Adj (fun t => t ≤ 2) := by
  refine ⟨[0, 1, 2], by simp, by simp, by simp, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    all_goals exact ⟨Set.mem_univ _, by norm_num [baseHom]⟩
  · norm_num [List.isChain_cons_cons, threeModel]

/-- Crossing transport yields the reflected two-edge path in the exact target
quad, with transformed endpoints and relation. -/
theorem reflectedBaseHom_twoEdgeCrossing :
    threeSymmetry.equiv baseHom ∈ TransportCrossing threeSymmetry
      Set.univ {0} {2} threeModel.Adj (fun t => t ≤ 2) :=
  source_subset_preimage_transport threeSymmetry Set.univ {0} {2}
    threeModel.Adj (fun t => t ≤ 2) baseHom_twoEdgeCrossing

/-- The general Hom model induced by a finite square-lattice domain and its
literal `height01` values. -/
def height01HomModel (D : Finset (ℤ × ℤ)) : FiniteHomModel D where
  Adj v w := ColoringAdjacent v.1 w.1
  frozen := internalBoundary D
  κ v := {FiniteHeight.height01 v.1}

/-- The source Hom space and the root's finite height type are exactly
isomorphic; adjacency and every frozen value are preserved definitionally. -/
def height01HomEquiv (D : Finset (ℤ × ℤ)) :
    Hom (height01HomModel D) ≃ FiniteHeight.Height01 D where
  toFun h := ⟨h.1, h.2.1, by
    intro v hv
    have hmem := h.2.2 v hv
    simpa [height01HomModel] using hmem⟩
  invFun h := ⟨h.1, h.2.1, by
    intro v hv
    have hmem := h.2.2 v hv
    simpa [height01HomModel] using hmem⟩
  left_inv h := by apply Subtype.ext; rfl
  right_inv h := by apply Subtype.ext; rfl

/-- Uniform counting measures transport between two finite types by an
arbitrary equivalence, not merely a self-equivalence. -/
lemma uniformPmfMeasure_map_equiv_between {α β : Type*}
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (e : α ≃ β) :
    Measure.map e (PMF.uniformOfFintype α).toMeasure =
      (PMF.uniformOfFintype β).toMeasure := by
  ext s hs
  letI := Fintype.ofFinite s
  letI := Fintype.ofFinite (e ⁻¹' s)
  rw [Measure.map_apply Measurable.of_discrete hs,
    PMF.toMeasure_uniformOfFintype_apply _ hs,
    PMF.toMeasure_uniformOfFintype_apply _ (hs.preimage Measurable.of_discrete)]
  have he : (e ⁻¹' s : Set α) ≃ s := e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr he, Fintype.card_congr e]

/-- Finiteness transports from the root finite-height construction. -/
@[instance_reducible] noncomputable def height01HomFinite (D : Finset (ℤ × ℤ))
    (a : ℤ × ℤ) (ha : a ∉ D) : Finite (Hom (height01HomModel D)) := by
  letI : Fintype (FiniteHeight.Height01 D) := FiniteHeight.height01Fintype D a ha
  exact Finite.of_injective (height01HomEquiv D) (height01HomEquiv D).injective

/-- Nonemptiness transports from the root's alternating proper colouring. -/
@[instance_reducible] noncomputable def height01HomNonempty (D : Finset (ℤ × ℤ))
    (hExt : FiniteHeight.ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    Nonempty (Hom (height01HomModel D)) := by
  letI : Fintype (FiniteHeight.Height01 D) := FiniteHeight.height01Fintype D a ha
  letI : Nonempty (FiniteHeight.Height01 D) :=
    ⟨(FiniteHeight.heightColorEquiv D hExt a ha).symm
      (alternatingSquareLatticeColoring D (by decide))⟩
  exact ⟨(height01HomEquiv D).symm (Classical.choice inferInstance)⟩

/-- The normalized uniform measure on the general Hom model maps exactly to
the root's actual finite uniform height law. -/
theorem map_uniformHomMeasure_eq_zeroEvenUniformMeasure (D : Finset (ℤ × ℤ))
    (hExt : FiniteHeight.ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    letI : Finite (Hom (height01HomModel D)) := height01HomFinite D a ha
    letI : Nonempty (Hom (height01HomModel D)) := height01HomNonempty D hExt a ha
    Measure.map (height01HomEquiv D) (FiniteHomModel.uniformMeasure (height01HomModel D)) =
      zeroEvenUniformMeasure D hExt a ha := by
  letI : Fintype (FiniteHeight.Height01 D) := FiniteHeight.height01Fintype D a ha
  letI : Nonempty (FiniteHeight.Height01 D) :=
    ⟨(FiniteHeight.heightColorEquiv D hExt a ha).symm
      (alternatingSquareLatticeColoring D (by decide))⟩
  letI : Finite (Hom (height01HomModel D)) := height01HomFinite D a ha
  letI : Nonempty (Hom (height01HomModel D)) := height01HomNonempty D hExt a ha
  change Measure.map (height01HomEquiv D)
    (PMF.uniformOfFintype (Hom (height01HomModel D))).toMeasure =
      (PMF.uniformOfFintype (FiniteHeight.Height01 D)).toMeasure
  exact uniformPmfMeasure_map_equiv_between (height01HomEquiv D)

end
end SquareIce.RaySpinka.SymmetricQuad.Client
