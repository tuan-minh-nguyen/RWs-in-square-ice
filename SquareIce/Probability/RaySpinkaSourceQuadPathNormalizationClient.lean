import SquareIce.Probability.RaySpinkaSourceQuadPathNormalization

/-!
# Nonvacuous source-quad client for crossing-path normalization

The geometry is the existing thirteen-vertex even diamond from
`RaySpinkaPlanarDualityM2`: its boundary is a proved simple diagonal circuit,
its boundary values are frozen, and `diamondHom` is an actual source `Hom`.
The deliberately redundant witness below backtracks and revisits both endpoint
arcs.  The general normalization theorem produces a genuine single-contact,
loop-free replacement on this same model and at the corrected level two.
-/

namespace SquareIce.RaySpinka.PlanarDuality.SourceQuadPathNormalizationClient

open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SymmetricQuad
open SquareIce.RaySpinka.PlanarDuality

/-- The public finite source-domain subtype underlying the root diamond. -/
abbrev ClientDiamondVertex := {v // v ∈ diamondDomain}

/-- Embed a concrete lattice point into the actual finite diamond. -/
def cdv (v : Vertex) (h : v ∈ diamondDomain := by decide) : ClientDiamondVertex :=
  ⟨v, h⟩

lemma diamondCross_symm (v w : ClientDiamondVertex)
    (h : DiamondCross v w) : DiamondCross w v := by
  exact crossAdjacent_symm' h

lemma diamondCross_irrefl (v : ClientDiamondVertex) : ¬ DiamondCross v v := by
  exact crossAdjacent_irrefl' v.1

/-- A genuine `h = 2` `×`-crossing which backtracks and revisits both arcs.
Here `u=(1,1)`, `o=(2,0)`, and `w=(3,-1)`. -/
def backtrackingHighPath : List ClientDiamondVertex :=
  [cdv (1, 1), cdv (2, 0), cdv (1, 1), cdv (2, 0),
    cdv (3, -1), cdv (2, 0), cdv (3, -1)]

/-- The redundant source witness still has genuine diagonal adjacency. -/
theorem backtrackingHighPath_chain :
    backtrackingHighPath.IsChain DiamondCross := by
  decide

/-- It has the required original start arc. -/
theorem backtrackingHighPath_head :
    backtrackingHighPath.head (by decide) ∈ diamondQuad.ab := by
  simp only [backtrackingHighPath, List.head_cons, diamondQuad,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact Or.inr (Or.inl (Subtype.ext rfl))

/-- It has the required original target arc. -/
theorem backtrackingHighPath_last :
    backtrackingHighPath.getLast (by decide) ∈ diamondQuad.cd := by
  simp only [backtrackingHighPath, List.getLast_cons_cons, List.getLast_singleton,
    diamondQuad, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact Or.inr (Or.inl (Subtype.ext rfl))

/-- Every vertex is in the diamond and has actual source height two. -/
theorem backtrackingHighPath_mem :
    ∀ z ∈ backtrackingHighPath, z ∈ diamondQuad.D ∧
      2 ≤ diamondHom.1 z := by
  intro z hz
  simp only [backtrackingHighPath, List.mem_cons, List.not_mem_nil,
    or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨Set.mem_univ _, by decide⟩

/-- The redundant list is a correct-level horizontal crossing in the actual
source `Hom` model. -/
theorem backtrackingHighPath_isCrossingPath :
    IsCrossingPath diamondQuad.D diamondQuad.ab diamondQuad.cd DiamondCross
      (fun z => 2 ≤ diamondHom.1 z) backtrackingHighPath :=
  ⟨by decide, backtrackingHighPath_head, backtrackingHighPath_last,
    backtrackingHighPath_mem, backtrackingHighPath_chain⟩

/-- Nonvacuity: the input list has repeated vertices. -/
theorem backtrackingHighPath_not_nodup :
    ¬ backtrackingHighPath.Nodup := by
  decide

/-- Nonvacuity: the starting arc occurs again after the initial vertex. -/
theorem backtrackingHighPath_revisits_start :
    ∃ z ∈ backtrackingHighPath.tail, z ∈ diamondQuad.ab := by
  refine ⟨cdv (1, 1), by decide, ?_⟩
  simp only [diamondQuad, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact Or.inr (Or.inl (Subtype.ext rfl))

/-- Nonvacuity: the target arc occurs before the final vertex. -/
theorem backtrackingHighPath_revisits_target :
    ∃ z ∈ backtrackingHighPath.dropLast, z ∈ diamondQuad.cd := by
  refine ⟨cdv (3, -1), by decide, ?_⟩
  simp only [diamondQuad, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact Or.inr (Or.inl (Subtype.ext rfl))

/-- The input itself therefore does not satisfy the new normalized predicate. -/
theorem backtrackingHighPath_not_normalized :
    ¬ IsNormalizedCrossingPath diamondQuad.D diamondQuad.ab diamondQuad.cd
      DiamondCross (fun z => 2 ≤ diamondHom.1 z) backtrackingHighPath := by
  intro h
  exact backtrackingHighPath_not_nodup h.2.1

/-- **Actual source-quad normalization client.**  The output is a sublist of
the deliberately redundant source witness, with the same domain, height,
relation and both endpoint arcs, and with all three new normalization
properties. -/
theorem backtrackingHighPath_normalizes :
    ∃ η, η.Sublist backtrackingHighPath ∧
      IsNormalizedCrossingPath diamondQuad.D diamondQuad.ab diamondQuad.cd
        DiamondCross (fun z => 2 ≤ diamondHom.1 z) η := by
  obtain ⟨η, hsub, _, hnorm⟩ :=
    exists_normalizedCrossingPath_of_isCrossingPath
      diamondCross_symm diamondCross_irrefl backtrackingHighPath_isCrossingPath
  exact ⟨η, hsub, hnorm⟩

/-- The same redundant witness belongs to the literal `horizontalGe 2` event. -/
theorem backtracking_diamondHom_horizontalGe_two :
    diamondHom ∈ horizontalGe (M := diamondModel) diamondQuad 2 := by
  exact ⟨backtrackingHighPath, backtrackingHighPath_isCrossingPath⟩

/-- The normalized event equality, instantiated on the actual admissible
source `Hom`; this is not a planar-complement or probability assertion. -/
theorem backtracking_diamondHom_normalized_horizontalGe_two :
    ∃ γ, IsNormalizedCrossingPath diamondQuad.D diamondQuad.ab diamondQuad.cd
      DiamondCross (fun z => 2 ≤ diamondHom.1 z) γ := by
  have h := backtracking_diamondHom_horizontalGe_two
  rw [horizontalGe_two_eq_normalized diamondQuad
    diamondCross_symm diamondCross_irrefl] at h
  exact h


/-- Lift source star adjacency to the same finite diamond. -/
def ClientDiamondStar (v w : ClientDiamondVertex) : Prop := StarAdjacent v.1 w.1

instance clientDiamondStarDecidable (v w : ClientDiamondVertex) :
    Decidable (ClientDiamondStar v w) := by
  unfold ClientDiamondStar StarAdjacent
  infer_instance

lemma clientDiamondStar_symm (v w : ClientDiamondVertex)
    (h : ClientDiamondStar v w) : ClientDiamondStar w v := by
  exact starAdjacent_symm' h

lemma clientDiamondStar_irrefl (v : ClientDiamondVertex) :
    ¬ ClientDiamondStar v v := by
  exact starAdjacent_irrefl' v.1

/-- The same four source boundary arcs, with the intended `*` vertical
relation rather than an ordinary-path substitute. -/
def diamondStarQuad : Quad ClientDiamondVertex where
  D := Set.univ
  ab := {cdv (0, 0), cdv (1, 1), cdv (2, 2)}
  bc := {cdv (2, 2), cdv (3, 1), cdv (4, 0)}
  cd := {cdv (4, 0), cdv (3, -1), cdv (2, -2)}
  da := {cdv (2, -2), cdv (1, -1), cdv (0, 0)}
  horizontalRel := DiamondCross
  verticalRel := ClientDiamondStar

/-- A genuine low source height: even vertices have value zero and odd
vertices have value one. -/
noncomputable def lowSourceHeight (v : Vertex) : ℤ := by
  classical
  exact if SquareIce.EvenFace v then 0 else 1

/-- The displayed low height satisfies every ordinary source edge. -/
theorem lowSourceHeight_isHeight : SquareIce.IsHeight lowSourceHeight := by
  rw [SquareIce.isHeight_iff_adjacent]
  intro v w hvw
  have hpar := SquareIce.RaySpinka.evenVertex_iff_not_of_adjacent hvw
  by_cases hv : SquareIce.EvenFace v
  · have hw : ¬ SquareIce.EvenFace w := hpar.mp hv
    simp [lowSourceHeight, hv, hw]
  · have hw : SquareIce.EvenFace w := by
      by_contra hnw
      exact hv (hpar.mpr hnw)
    simp [lowSourceHeight, hv, hw]

/-- An all-frozen actual source `Hom` model for the low configuration. -/
noncomputable def lowDiamondModel : FiniteHomModel ClientDiamondVertex where
  Adj v w := OrdinaryAdjacent v.1 w.1
  frozen := Finset.univ
  κ v := {lowSourceHeight v.1}

/-- The unique displayed configuration in the low all-frozen model. -/
noncomputable def lowDiamondHom : Hom lowDiamondModel where
  val v := lowSourceHeight v.1
  property := by
    refine ⟨?_, ?_⟩
    · intro v w hvw
      exact ((SquareIce.isHeight_iff_adjacent lowSourceHeight).mp lowSourceHeight_isHeight)
        v.1 w.1 hvw
    · intro v hv
      exact Set.mem_singleton _

noncomputable instance lowDiamondHomFinite : Finite (Hom lowDiamondModel) := by
  classical
  let _ : ∀ v, Finite (lowDiamondModel.κ v) := fun v => by
    change Finite ({lowSourceHeight v.1} : Set ℤ)
    infer_instance
  exact FiniteHomModel.finiteOfAllFrozen lowDiamondModel (fun v => Finset.mem_univ v)

noncomputable instance lowDiamondHomNonempty : Nonempty (Hom lowDiamondModel) :=
  ⟨lowDiamondHom⟩

/-- A low `*`-vertical witness following the `bc`, `cd`, and `da` boundary
arcs.  Its second vertex revisits `bc`, so contact trimming is necessary even
though the list has no repeated vertex. -/
def lowVerticalPath : List ClientDiamondVertex :=
  [cdv (2, 2), cdv (3, 1), cdv (4, 0), cdv (3, -1), cdv (2, -2)]

lemma evenFace_of_mem_lowVerticalPath {v : ClientDiamondVertex}
    (hv : v ∈ lowVerticalPath) : SquareIce.EvenFace v.1 := by
  simp only [lowVerticalPath, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

/-- All steps are genuine source star steps. -/
theorem lowVerticalPath_chain : lowVerticalPath.IsChain ClientDiamondStar := by
  decide

/-- The low boundary witness is a correct-level vertical `*`-crossing. -/
theorem lowVerticalPath_isCrossingPath :
    IsCrossingPath diamondStarQuad.D diamondStarQuad.bc diamondStarQuad.da
      ClientDiamondStar (fun z => lowDiamondHom.1 z ≤ 1) lowVerticalPath := by
  refine ⟨by decide, ?_, ?_, ?_, lowVerticalPath_chain⟩
  · simp [lowVerticalPath, diamondStarQuad, cdv]
  · simp [lowVerticalPath, diamondStarQuad, cdv]
  · intro z hz
    have he := evenFace_of_mem_lowVerticalPath hz
    exact ⟨Set.mem_univ _, by simp [lowDiamondHom, lowSourceHeight, he]⟩

/-- Nonvacuity of vertical contact trimming: the second vertex is another
point of the starting `bc` arc. -/
theorem lowVerticalPath_revisits_start :
    ∃ z ∈ lowVerticalPath.tail, z ∈ diamondStarQuad.bc := by
  refine ⟨cdv (3, 1), by decide, ?_⟩
  simp [diamondStarQuad, cdv]

/-- Hence this particular source path is not contact-normalized. -/
theorem lowVerticalPath_not_normalized :
    ¬ IsNormalizedCrossingPath diamondStarQuad.D diamondStarQuad.bc
      diamondStarQuad.da ClientDiamondStar
      (fun z => lowDiamondHom.1 z ≤ 1) lowVerticalPath := by
  intro h
  obtain ⟨z, hz, hzbc⟩ := lowVerticalPath_revisits_start
  exact h.2.2.1 z hz hzbc

/-- Actual vertical source-star normalization, with all four original data
(`D`, `bc`, `da`, the star relation, and the low height) unchanged. -/
theorem lowVerticalPath_normalizes :
    ∃ η, η.Sublist lowVerticalPath ∧
      IsNormalizedCrossingPath diamondStarQuad.D diamondStarQuad.bc
        diamondStarQuad.da ClientDiamondStar
        (fun z => lowDiamondHom.1 z ≤ 1) η := by
  obtain ⟨η, hsub, _, hnorm⟩ :=
    exists_normalizedCrossingPath_of_isCrossingPath
      clientDiamondStar_symm clientDiamondStar_irrefl
      lowVerticalPath_isCrossingPath
  exact ⟨η, hsub, hnorm⟩

/-- The same path belongs to the literal corrected `verticalLe 1` event. -/
theorem lowDiamondHom_verticalLe_one :
    lowDiamondHom ∈ verticalLe (M := lowDiamondModel) diamondStarQuad 1 := by
  exact ⟨lowVerticalPath, lowVerticalPath_isCrossingPath⟩

/-- Nonvacuous instantiation of the corrected vertical normalized event
identity on the actual low source `Hom`. -/
theorem lowDiamondHom_normalized_verticalLe_one :
    ∃ γ, IsNormalizedCrossingPath diamondStarQuad.D diamondStarQuad.bc
      diamondStarQuad.da ClientDiamondStar
      (fun z => lowDiamondHom.1 z ≤ 1) γ := by
  have h := lowDiamondHom_verticalLe_one
  rw [verticalLe_one_eq_normalized diamondStarQuad
    clientDiamondStar_symm clientDiamondStar_irrefl] at h
  exact h

/-- The vertical client is admissible and genuinely source-star, while its
untrimmed witness revisits the starting arc. -/
theorem lowVertical_normalization_certificate :
    Finite (Hom lowDiamondModel) ∧ Nonempty (Hom lowDiamondModel) ∧
      lowVerticalPath.IsChain ClientDiamondStar ∧
      (∃ z ∈ lowVerticalPath.tail, z ∈ diamondStarQuad.bc) ∧
      ∃ η, η.Sublist lowVerticalPath ∧
        IsNormalizedCrossingPath diamondStarQuad.D diamondStarQuad.bc
          diamondStarQuad.da ClientDiamondStar
          (fun z => lowDiamondHom.1 z ≤ 1) η :=
  ⟨lowDiamondHomFinite, lowDiamondHomNonempty, lowVerticalPath_chain,
    lowVerticalPath_revisits_start, lowVerticalPath_normalizes⟩

/-- A compact nonvacuity certificate: genuine simple source boundary,
admissible frozen-boundary `Hom`, a raw crossing which is not normalized, and
an actually produced normalized replacement. -/
theorem sourceQuad_normalization_certificate :
    diamondCircuitPolygon.IsSimple ∧ DiamondAdmissible ∧
      ¬ IsNormalizedCrossingPath diamondQuad.D diamondQuad.ab diamondQuad.cd
        DiamondCross (fun z => 2 ≤ diamondHom.1 z) backtrackingHighPath ∧
      ∃ η, η.Sublist backtrackingHighPath ∧
        IsNormalizedCrossingPath diamondQuad.D diamondQuad.ab diamondQuad.cd
          DiamondCross (fun z => 2 ≤ diamondHom.1 z) η :=
  ⟨diamondCircuitPolygon_isSimple, diamond_admissible,
    backtrackingHighPath_not_normalized, backtrackingHighPath_normalizes⟩

end SquareIce.RaySpinka.PlanarDuality.SourceQuadPathNormalizationClient
