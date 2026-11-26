import SquareIce.Probability.RaySpinkaInitialLoopPosterior
import SquareIce.Probability.RaySpinkaRepeatedOuterLoss
import SquareIce.Probability.RaySpinkaSimpleDiagonalGeometry

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# Nontrivial source client for initial outermost-loop conditioning

The initial law is `FiniteAlternating.uniformHeight01Law (diamond 6)`.  The
revealed loop is a closed simple even diagonal circuit on the radius-four
Manhattan boundary, with integer height two.  Conditioning fixes only the
radius-six-to-radius-four shell and that loop; every admissible height in the
radius-four interior remains free.  The fibre-stability proof below is a
planar circuit-avoidance argument, not a sign-reflection argument.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.InitialLoopPosterior.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A nearest-neighbour step constrained to a prescribed vertex set. -/
def VertexStep (S : Set (ℤ × ℤ)) (a b : ℤ × ℤ) : Prop :=
  ColoringAdjacent a b ∧ a ∈ S ∧ b ∈ S

lemma vertexStep_symm {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : VertexStep S a b) : VertexStep S b a :=
  ⟨coloringAdjacent_symm h.1, h.2.2, h.2.1⟩

lemma vertexReach_symm {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : Relation.ReflTransGen (VertexStep S) a b) :
    Relation.ReflTransGen (VertexStep S) b a := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih => exact Relation.ReflTransGen.head (vertexStep_symm hbc) ih

/-- Every point of a diamond reaches the origin by inward nearest-neighbour
steps which never leave the diamond. -/
lemma reach_origin_within_diamond {n : ℕ} {z : ℤ × ℤ} (hz : z ∈ diamond n) :
    Relation.ReflTransGen (VertexStep (diamond n : Set (ℤ × ℤ))) z 0 := by
  induction hr : latticeRadius z using Nat.strong_induction_on generalizing z with
  | h r ih =>
      by_cases hz0 : z = 0
      · subst z; exact Relation.ReflTransGen.refl
      obtain ⟨w, hzw, hrw⟩ := exists_adjacent_toOrigin_of_ne_zero hz0
      have hw : w ∈ diamond n := by
        rw [mem_diamond_iff_latticeRadius] at hz ⊢
        omega
      apply Relation.ReflTransGen.head ⟨hzw, hz, hw⟩
      exact ih (latticeRadius w) (by omega) hw rfl

lemma diamond_vertexConnected (n : ℕ) :
    VertexConnected (diamond n : Set (ℤ × ℤ)) := by
  refine ⟨⟨0, by simp [mem_diamond_iff_latticeRadius, latticeRadius]⟩, ?_⟩
  intro z hz w hw
  exact (reach_origin_within_diamond (n := n) hz).trans
    (vertexReach_symm (reach_origin_within_diamond (n := n) hw))

/-- A path which starts outside a diamond and avoids its complete boundary
cannot enter it. -/
lemma not_mem_diamond_of_avoiding_repeatedReach {n : ℕ} {z w : ℤ × ℤ}
    (hz : z ∉ diamond n)
    (h : Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n)) z w) :
    w ∉ diamond n := by
  induction h with
  | refl => exact hz
  | @tail x y hxy hyz ih =>
      intro hy
      exact hyz.2.2 (mem_repeatedCircuit_of_inside_outside hy ih
        (coloringAdjacent_symm hyz.1))

/-- Boundary-avoiding exterior paths are paths in the complement. -/
lemma complementReach_of_avoiding_repeatedReach {n : ℕ} {z w : ℤ × ℤ}
    (hz : z ∉ diamond n)
    (h : Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n)) z w) :
    Relation.ReflTransGen
      (VertexStep ((diamond n : Set (ℤ × ℤ))ᶜ)) z w := by
  induction h with
  | refl => exact .refl
  | @tail x y hxy hyz ih =>
      apply ih.tail
      exact ⟨hyz.1, not_mem_diamond_of_avoiding_repeatedReach hz hxy,
        not_mem_diamond_of_avoiding_repeatedReach hz (hxy.tail hyz)⟩

lemma diamond_complement_vertexConnected (n : ℕ) :
    VertexConnected ((diamond n : Set (ℤ × ℤ))ᶜ) := by
  let e : ℤ × ℤ := ((n : ℤ) + 1, (n : ℤ) + 1)
  have he : e ∉ diamond n := (repeatedGeometry n).exterior_not_mem
  refine ⟨⟨e, he⟩, ?_⟩
  intro z hz w hw
  have pz := complementReach_of_avoiding_repeatedReach hz
    (reach_repeated_exterior_of_not_mem_diamond hz)
  have pw := complementReach_of_avoiding_repeatedReach hw
    (reach_repeated_exterior_of_not_mem_diamond hw)
  exact pz.trans (vertexReach_symm pw)

/-- The radius-six initial domain satisfies the exact hypothesis of the
source's finite uniform height/colouring law. -/
theorem diamondSix_finiteSimplyConnected :
    FiniteSimplyConnected (diamond 6) :=
  ⟨diamond_vertexConnected 6, diamond_complement_vertexConnected 6⟩

/-- The radius-six boundary as an explicit closed diagonal cycle. -/
def closedSixCircuit : List (ℤ × ℤ) :=
  [(0, -6), (1, -5), (2, -4), (3, -3), (4, -2), (5, -1), (6, 0),
    (5, 1), (4, 2), (3, 3), (2, 4), (1, 5), (0, 6),
    (-1, 5), (-2, 4), (-3, 3), (-4, 2), (-5, 1), (-6, 0),
    (-5, -1), (-4, -2), (-3, -3), (-2, -4), (-1, -5), (0, -6)]

lemma mem_closedSixCircuit_iff_latticeRadius {z : ℤ × ℤ} :
    z ∈ closedSixCircuit ↔ latticeRadius z = 6 := by
  constructor
  · intro hz
    simp only [closedSixCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [latticeRadius]
  · intro hr
    rcases z with ⟨x, y⟩
    change x.natAbs + y.natAbs = 6 at hr
    have hx : x.natAbs ≤ 6 := by omega
    have hy : y.natAbs ≤ 6 := by omega
    have hxlo : -6 ≤ x := by omega
    have hxhi : x ≤ 6 := by omega
    have hylo : -6 ≤ y := by omega
    have hyhi : y ≤ 6 := by omega
    interval_cases x <;> interval_cases y <;>
      norm_num [closedSixCircuit] at *

@[simp] lemma mem_closedSixCircuit {z : ℤ × ℤ} :
    z ∈ closedSixCircuit ↔ z ∈ outerSixCircuit := by
  rw [mem_closedSixCircuit_iff_latticeRadius, mem_outerSixCircuit_iff_latticeRadius]

/-- A closed source-faithful radius-six parent with the same enclosed domain
and separating exterior as the existing certificate. -/
def closedSixGeometry : LoopGeometry (0 : ℤ × ℤ) where
  circuit := closedSixCircuit
  enclosed := diamond 6
  exterior := (8, 8)
  target_mem := outerSixGeometry.target_mem
  circuit_subset := by
    intro z hz
    exact outerSixGeometry.circuit_subset z (mem_closedSixCircuit.mp hz)
  exterior_not_mem := outerSixGeometry.exterior_not_mem
  exterior_not_circuit := by
    intro hz
    exact outerSixGeometry.exterior_not_circuit (mem_closedSixCircuit.mp hz)
  separates := by
    intro z
    have hs := outerSixGeometry.separates z
    change z ∈ diamond 6 ↔ z ∈ outerSixCircuit ∨
      ¬ Relation.ReflTransGen (AvoidingColoringStep outerSixCircuit) z (8, 8) at hs
    have hrel : AvoidingColoringStep closedSixCircuit =
        AvoidingColoringStep outerSixCircuit := by
      funext x y
      simp only [AvoidingColoringStep, mem_closedSixCircuit]
    simp only [mem_closedSixCircuit, hrel]
    exact hs
  level := by intro z hz; simp
  circuit_ne := by simp [closedSixCircuit]

/-- The initial parent is itself a closed simple even diagonal source loop. -/
theorem closedSix_simpleDiagonalLoop : SimpleDiagonalLoop closedSixGeometry := by
  refine { even := ?_, chain := ?_, closed := ?_, simple := ?_, nontrivial := ?_ }
  · norm_num [closedSixGeometry, closedSixCircuit, EvenVertex, Int.even_iff]
  · norm_num [closedSixGeometry, closedSixCircuit, DiagonalAdjacent,
      List.isChain_cons_cons]
  · decide
  · decide
  · decide

/-- The complete radius-six source circuit is exactly the internal boundary,
and all its vertices are even. -/
theorem outerSix_initialBoundaryCircuit :
    InitialBoundaryCircuit closedSixGeometry := by
  constructor
  · intro z
    constructor
    · intro hzc
      have hr : latticeRadius z.1 = 6 := mem_closedSixCircuit_iff_latticeRadius.mp hzc
      obtain ⟨w, hzw, hrw⟩ := exists_adjacent_fromOrigin z.1
      have hw : w ∉ diamond 6 := by
        rw [mem_diamond_iff_latticeRadius]
        omega
      change (⟨z.1, z.2⟩ : ↥(diamond 6)) ∈ internalBoundary (diamond 6)
      rw [mem_internalBoundary]
      rcases hzw with h | h | h | h
      · exact Or.inl (by simpa [← h] using hw)
      · apply Or.inr (Or.inr (Or.inl ?_))
        have heq : west z.1 = w := by
          rw [← h]; simp [west, east]
        rw [heq]
        exact hw
      · exact Or.inr (Or.inl (by simpa [← h] using hw))
      · apply Or.inr (Or.inr (Or.inr ?_))
        have heq : south z.1 = w := by
          rw [← h]; simp [south, north]
        rw [heq]
        exact hw
    · intro hz
      rw [mem_internalBoundary] at hz
      rcases hz with he | hn | hw | hs
      · exact mem_closedSixCircuit.mpr
          (mem_outerSixCircuit_of_inside_outside z.2 he (Or.inl rfl))
      · exact mem_closedSixCircuit.mpr (mem_outerSixCircuit_of_inside_outside z.2 hn
          (Or.inr (Or.inr (Or.inl rfl))))
      · apply mem_closedSixCircuit.mpr
        apply mem_outerSixCircuit_of_inside_outside z.2 hw
        exact Or.inr (Or.inl (by simp [west, east]))
      · apply mem_closedSixCircuit.mpr
        apply mem_outerSixCircuit_of_inside_outside z.2 hs
        exact Or.inr (Or.inr (Or.inr (by simp [south, north])))
  · exact fun z hz => evenVertex_of_mem_outerSixCircuit (mem_closedSixCircuit.mp hz)

/-- The actual six-cone is an admissible initial alternating-boundary height. -/
def sixConeInitialHeight : Height01 (diamond 6) where
  val z := sixConeHeight z.1
  property := by
    constructor
    · intro z w hzw
      exact (isHeight_iff_adjacent sixConeHeight).mp sixConeHeight_isHeight z.1 w.1 hzw
    · intro z hz
      have hzc' : z.1 ∈ closedSixGeometry.circuit :=
        (outerSix_initialBoundaryCircuit.1 z).mpr hz
      have hzc : z.1 ∈ outerSixCircuit := mem_closedSixCircuit.mp hzc'
      change sixConeHeight z.1 = parityHeight z.1
      rw [sixConeHeight_on_outerSixCircuit hzc,
        parityHeight_eq_zero_of_circuit outerSix_initialBoundaryCircuit hzc']

/-- A parent anchor on the radius-six circuit. -/
def outerSixAnchor : (closedSixGeometry.enclosed : Set (ℤ × ℤ)) :=
  ⟨(6, 0), by norm_num [closedSixGeometry, mem_diamond]⟩

lemma outerSixAnchor_circuit : outerSixAnchor.1 ∈ closedSixGeometry.circuit := by
  change (6, 0) ∈ closedSixCircuit
  simp [closedSixCircuit]

/-- The source's radius-four circuit in closed-list form. -/
def closedFourCircuit : List (ℤ × ℤ) := outerDiamondCircuit ++ [(0, -4)]

@[simp] lemma mem_closedFourCircuit {z : ℤ × ℤ} :
    z ∈ closedFourCircuit ↔ z ∈ outerDiamondCircuit := by
  simp only [closedFourCircuit, List.mem_append, List.mem_singleton]
  constructor
  · rintro (hz | rfl)
    · exact hz
    · simp [outerDiamondCircuit]
  · exact fun hz => Or.inl hz

/-- The actual closed simple diagonal child used for conditioning. -/
def closedFourGeometry : LoopGeometry (0 : ℤ × ℤ) where
  circuit := closedFourCircuit
  enclosed := diamond 4
  exterior := (6, 6)
  target_mem := outerDiamondGeometry.target_mem
  circuit_subset := by
    intro z hz
    exact mem_diamond_four_of_mem_outerDiamondCircuit (mem_closedFourCircuit.mp hz)
  exterior_not_mem := outerDiamondGeometry.exterior_not_mem
  exterior_not_circuit := by norm_num [closedFourCircuit, outerDiamondCircuit]
  separates := by
    intro z
    have hs := outerDiamondGeometry.separates z
    change z ∈ diamond 4 ↔ z ∈ outerDiamondCircuit ∨
      ¬ Relation.ReflTransGen (AvoidingColoringStep outerDiamondCircuit) z (6, 6) at hs
    have hrel : AvoidingColoringStep closedFourCircuit =
        AvoidingColoringStep outerDiamondCircuit := by
      funext x y
      simp only [AvoidingColoringStep, mem_closedFourCircuit]
    simp only [mem_closedFourCircuit, hrel]
    exact hs
  level := by intro z hz; simp
  circuit_ne := by simp [closedFourCircuit, outerDiamondCircuit]

/-- The revealed circuit is precisely the source's closed simple even
`×`-loop, including the closure and nontriviality conditions. -/
theorem closedFour_simpleDiagonalLoop : SimpleDiagonalLoop closedFourGeometry := by
  refine { even := ?_, chain := ?_, closed := ?_, simple := ?_, nontrivial := ?_ }
  · norm_num [closedFourGeometry, closedFourCircuit, outerDiamondCircuit,
      EvenVertex, Int.even_iff]
  · norm_num [closedFourGeometry, closedFourCircuit, outerDiamondCircuit,
      DiagonalAdjacent, List.isChain_cons_cons]
  · decide
  · decide
  · decide

/-- A child anchor on the revealed radius-four circuit. -/
def closedFourAnchor : (closedFourGeometry.enclosed : Set (ℤ × ℤ)) :=
  ⟨(4, 0), by norm_num [closedFourGeometry, mem_diamond]⟩

lemma closedFourAnchor_circuit : closedFourAnchor.1 ∈ closedFourGeometry.circuit := by
  change (4, 0) ∈ closedFourCircuit
  simp [closedFourCircuit, outerDiamondCircuit]

lemma outerSixAnchor_not_mem_closedFour :
    outerSixAnchor.1 ∉ closedFourGeometry.enclosed := by
  norm_num [outerSixAnchor, closedFourGeometry, mem_diamond]

lemma outerSix_circuit_avoids_closedFour :
    ∀ z ∈ closedSixGeometry.circuit, z ∉ closedFourGeometry.enclosed := by
  intro z hz
  change z ∈ closedSixCircuit at hz
  rw [mem_closedSixCircuit_iff_latticeRadius] at hz
  change z ∉ diamond 4
  rw [mem_diamond_iff_latticeRadius]
  omega

/-- Restriction of an initial height to its ambient parent domain. -/
lemma extended_initial_of_mem (h : Height01 (diamond 6)) {z : ℤ × ℤ}
    (hz : z ∈ diamond 6) :
    extendedHeight closedSixGeometry
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h) z = h.1 ⟨z, hz⟩ := by
  change extendInterior closedSixGeometry
    (initialToInterior closedSixGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit h).1.1 z = h.1 ⟨z, hz⟩
  rw [extendInterior_of_mem closedSixGeometry _ hz]
  rfl

lemma extended_sixConeInitial_of_mem {z : ℤ × ℤ} (hz : z ∈ diamond 6) :
    extendedHeight closedSixGeometry
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) z = sixConeHeight z := by
  rw [extended_initial_of_mem sixConeInitialHeight hz]
  rfl

lemma closedFour_circuitHeight_reference :
    circuitHeight closedFourGeometry
      (extendedHeight closedSixGeometry (initialInteriorEquiv closedSixGeometry
        outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
        sixConeInitialHeight)) = 2 := by
  change extendedHeight closedSixGeometry (initialInteriorEquiv closedSixGeometry
    outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
    sixConeInitialHeight) (0, -4) = 2
  have hz6 : (0, -4) ∈ diamond 6 := by norm_num [mem_diamond]
  rw [extended_sixConeInitial_of_mem hz6]
  norm_num [sixConeHeight_eq, latticeRadius]

/-- The reference six-cone makes the closed radius-four circuit an eligible
exact level-two child of the initial parent. -/
lemma closedFour_child_initial : EssentialChildGeometry closedFourGeometry
    (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit sixConeInitialHeight) := by
  refine ⟨diamond_mono (show 4 ≤ 6 by omega), ?_, ?_⟩
  · change |circuitHeight closedFourGeometry
      (extendedHeight closedSixGeometry (initialInteriorEquiv closedSixGeometry
        outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
        sixConeInitialHeight)) - 0| = 2
    rw [closedFour_circuitHeight_reference]
    norm_num
  · intro z hz
    have hz4 : z ∈ diamond 4 := mem_diamond_four_of_mem_outerDiamondCircuit
      (mem_closedFourCircuit.mp hz)
    have hz6 : z ∈ diamond 6 := diamond_mono (show 4 ≤ 6 by omega) hz4
    rw [closedFour_circuitHeight_reference, extended_sixConeInitial_of_mem hz6]
    exact sixConeHeight_on_outerDiamondCircuit (mem_closedFourCircuit.mp hz)

lemma agrees_sixCone_outside_four_of_shell (h : Height01 (diamond 6))
    (hh : RemainingShell closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial
      h) {z : ℤ × ℤ} (hz6 : z ∈ diamond 6) (hz4 : z ∉ diamond 4) :
    extendedHeight closedSixGeometry
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h) z = sixConeHeight z := by
  rw [extended_initial_of_mem h hz6]
  have hs := hh.1 (⟨z, hz6⟩ : (closedSixGeometry.enclosed : Set (ℤ × ℤ))) hz4
  exact hs

/-- Symmetry of circuit-avoiding nearest-neighbour reachability. -/
lemma avoidingReach_symm_client {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih =>
      exact (Relation.ReflTransGen.head
        ⟨coloringAdjacent_symm hbc.1, hbc.2.2, hbc.2.1⟩ ih)

lemma not_mem_diamond_four_of_outerAvoidingReach {z w : ℤ × ℤ}
    (hz : z ∉ diamond 4)
    (h : Relation.ReflTransGen (AvoidingColoringStep outerDiamondCircuit) z w) :
    w ∉ diamond 4 := by
  induction h with
  | refl => exact hz
  | @tail x y hxy hyz ih =>
      intro hy
      exact hyz.2.2 (mem_outerDiamondCircuit_of_inside_outside hy ih
        (coloringAdjacent_symm hyz.1))

/-- An exterior path avoiding the complete boundary also avoids every circuit
contained in the enclosed diamond. -/
lemma avoidingReach_of_outsideFour {C : List (ℤ × ℤ)}
    (hC : ∀ z ∈ C, z ∈ diamond 4) {z w : ℤ × ℤ} (hz : z ∉ diamond 4)
    (h : Relation.ReflTransGen (AvoidingColoringStep outerDiamondCircuit) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction h with
  | refl => exact .refl
  | @tail x y hxy hyz ih =>
      apply ih.tail
      refine ⟨hyz.1, ?_, ?_⟩
      · intro hx
        exact not_mem_diamond_four_of_outerAvoidingReach hz hxy (hC x hx)
      · intro hy
        exact not_mem_diamond_four_of_outerAvoidingReach hz (hxy.tail hyz) (hC y hy)

/-- Reach the designated exterior of a competing loop from any point outside
the radius-four diamond, without meeting its circuit. -/
lemma reach_competitor_exterior_of_outsideFour (h : Height01 (diamond 6))
    {δ : LoopGeometry 0}
    (hδ : EssentialChildGeometry δ
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h))
    (hC : ∀ z ∈ δ.circuit, z ∈ diamond 4) {z : ℤ × ℤ} (hz : z ∉ diamond 4) :
    Relation.ReflTransGen (AvoidingColoringStep δ.circuit) z δ.exterior := by
  let parent := initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
    outerSix_initialBoundaryCircuit h
  have he4 : parent.certificate.exterior ∉ diamond 4 := by
    change (8, 8) ∉ diamond 4
    norm_num [mem_diamond]
  have h₁ := avoidingReach_of_outsideFour hC hz
    (reach_exterior_of_not_mem_diamond_four hz)
  have h₂ := avoidingReach_of_outsideFour hC (by norm_num [mem_diamond])
    (avoidingReach_symm_client (reach_exterior_of_not_mem_diamond_four he4))
  have hnot : parent.certificate.exterior ∉ δ.enclosed := by
    intro he
    exact parent.certificate.exterior_not_mem (hδ.1 he)
  have h₃ : Relation.ReflTransGen (AvoidingColoringStep δ.circuit)
      parent.certificate.exterior δ.exterior := by
    by_contra hn
    exact hnot ((δ.separates parent.certificate.exterior).mpr (Or.inr hn))
  exact h₁.trans (h₂.trans h₃)

/-- Planar enclosure truncation: every certified loop whose circuit is in the
radius-four diamond has its entire enclosed domain in that diamond. -/
lemma enclosed_subset_four_of_circuit_subset (h : Height01 (diamond 6))
    {δ : LoopGeometry 0}
    (hδ : EssentialChildGeometry δ
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h))
    (hC : ∀ z ∈ δ.circuit, z ∈ diamond 4) : δ.enclosed ⊆ diamond 4 := by
  intro z hz
  by_contra hz4
  have hn := ((δ.separates z).mp hz).resolve_left (fun hzc => hz4 (hC z hzc))
  exact hn (reach_competitor_exterior_of_outsideFour h hδ hC hz4)

/-- If a competing loop has exactly the radius-four enclosed domain, its
circuit contains the complete radius-four boundary. -/
lemma outerCircuit_subset_of_enclosed_eq_four (h : Height01 (diamond 6))
    {δ : LoopGeometry 0}
    (hδ : EssentialChildGeometry δ
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h))
    (hdom : δ.enclosed = diamond 4)
    (hC : ∀ z ∈ δ.circuit, z ∈ diamond 4) :
    ∀ z ∈ outerDiamondCircuit, z ∈ δ.circuit := by
  intro z hzouter
  by_contra hzc
  obtain ⟨w, hw4, hwz⟩ := exists_adjacent_outside_diamond_four_of_mem_outerCircuit hzouter
  have hstep : AvoidingColoringStep δ.circuit z w := by
    refine ⟨coloringAdjacent_symm hwz, hzc, ?_⟩
    intro hwc
    exact hw4 (hC w hwc)
  have hreach := Relation.ReflTransGen.head hstep
    (reach_competitor_exterior_of_outsideFour h hδ hC hw4)
  have hzmem : z ∈ δ.enclosed := by
    rw [hdom]
    exact mem_diamond_four_of_mem_outerDiamondCircuit hzouter
  exact (((δ.separates z).mp hzmem).resolve_left hzc) hreach

lemma closedFour_childLevel_reference :
    childLevel closedSixGeometry closedFourGeometry zero_even
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight)
      closedFour_child_initial = 2 := closedFour_circuitHeight_reference

/-- Every height in the observed shell has exact level two on the fixed
revealed circuit. -/
lemma closedFour_circuitHeight_of_shell (h : Height01 (diamond 6))
    (hh : RemainingShell closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial h) :
    circuitHeight closedFourGeometry
      (extendedHeight closedSixGeometry (initialInteriorEquiv closedSixGeometry
        outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit h)) = 2 := by
  have hz6 : (0, -4) ∈ diamond 6 := by norm_num [mem_diamond]
  have hzc : (0, -4) ∈ closedFourGeometry.circuit := by
    simp [closedFourGeometry, closedFourCircuit, outerDiamondCircuit]
  have hs := hh.2 (⟨(0, -4), hz6⟩ : (closedSixGeometry.enclosed : Set (ℤ × ℤ))) hzc
  rw [closedFour_childLevel_reference] at hs
  change extendedHeight closedSixGeometry (initialInteriorEquiv closedSixGeometry
    outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit h) (0, -4) = 2
  rw [extended_initial_of_mem h hz6]
  exact hs

/-- The fixed revealed circuit remains eligible after arbitrary source-
admissible resampling of its enclosed interior. -/
lemma closedFour_eligible_of_shell (h : Height01 (diamond 6))
    (hh : RemainingShell closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial h) :
    EssentialChildGeometry closedFourGeometry
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h) := by
  refine ⟨diamond_mono (show 4 ≤ 6 by omega), ?_, ?_⟩
  · change |circuitHeight closedFourGeometry
      (extendedHeight closedSixGeometry (initialInteriorEquiv closedSixGeometry
        outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit h)) - 0| = 2
    rw [closedFour_circuitHeight_of_shell h hh]
    norm_num
  · intro z hz
    have hz4 : z ∈ diamond 4 := mem_diamond_four_of_mem_outerDiamondCircuit
      (mem_closedFourCircuit.mp hz)
    have hz6 : z ∈ diamond 6 := diamond_mono (show 4 ≤ 6 by omega) hz4
    rw [closedFour_circuitHeight_of_shell h hh, extended_initial_of_mem h hz6]
    have hs := hh.2 (⟨z, hz6⟩ : (closedSixGeometry.enclosed : Set (ℤ × ℤ))) hz
    rw [closedFour_childLevel_reference] at hs
    exact hs

/-- On the revealed shell, every circuit of every eligible competitor lies in
the radius-four diamond. -/
lemma competitor_circuit_subset_four_of_shell (h : Height01 (diamond 6))
    (hh : RemainingShell closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial h)
    {η : LoopGeometry 0}
    (hη : EssentialChildGeometry η
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h)) :
    ∀ z ∈ η.circuit, z ∈ diamond 4 := by
  intro z hz
  by_cases hz4 : z ∈ diamond 4
  · exact hz4
  have hz6 : z ∈ diamond 6 := hη.1 (η.circuit_subset z hz)
  have hconst := hη.2.2 z hz
  have hagree := agrees_sixCone_outside_four_of_shell h hh hz6 hz4
  have htwo := hη.2.1
  change |circuitHeight η (extendedHeight closedSixGeometry
    (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit h)) - 0| = 2 at htwo
  rw [← hconst, hagree, sub_zero] at htwo
  have hnonneg := sixConeHeight_nonneg_of_mem_diamond_six hz6
  rw [abs_of_nonneg hnonneg, sixConeHeight_eq] at htwo
  have hr : latticeRadius z = 4 := by
    simp only [latticeRadius]
    omega
  exact mem_diamond_four_of_mem_outerDiamondCircuit
    (mem_outerDiamondCircuit_iff_latticeRadius.mpr hr)

/-- The concrete saturation theorem: arbitrary admissible resampling of the
radius-four interior leaves the specified closed circuit outermost and keeps
its exact integer level two. -/
theorem closedFour_revealedFiberStable :
    RevealedFiberStable closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial := by
  intro h hh
  have houter : SourceOutermostChild closedFourGeometry
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h) := by
    refine ⟨closedFour_eligible_of_shell h hh, ?_⟩
    intro η hη
    exact enclosed_subset_four_of_circuit_subset h hη
      (competitor_circuit_subset_four_of_shell h hh hη)
  refine ⟨houter, ?_⟩
  rw [closedFour_childLevel_reference]
  exact closedFour_circuitHeight_of_shell h hh

/-- The repository's fresh-catalogue selector also has the forced enclosed
domain and exact integer height throughout the observed shell. -/
lemma genuineOutermost_of_closedFour_shell (h : Height01 (diamond 6))
    (hh : RemainingShell closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial h)
    {γ : LoopGeometry 0}
    (hγ : genuineOutermostEssentialGeometry?
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h) = some γ) :
    γ.enclosed = diamond 4 ∧
      circuitHeight γ (extendedHeight closedSixGeometry
        (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
          outerSix_initialBoundaryCircuit h)) = 2 := by
  have hγeligible := genuineOutermostEssentialGeometry?_eligible hγ
  have hC := competitor_circuit_subset_four_of_shell h hh hγeligible
  have hdom : γ.enclosed = diamond 4 := by
    apply genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum
      (closedFour_eligible_of_shell h hh) _ hγ
    intro η hη
    exact enclosed_subset_four_of_circuit_subset h hη
      (competitor_circuit_subset_four_of_shell h hh hη)
  refine ⟨hdom, ?_⟩
  have hboundary := outerCircuit_subset_of_enclosed_eq_four h hγeligible hdom hC
  have hzouter : (0, -4) ∈ outerDiamondCircuit := by simp [outerDiamondCircuit]
  have hzγ := hboundary (0, -4) hzouter
  have hz6 : (0, -4) ∈ diamond 6 := by norm_num [mem_diamond]
  have hzc : (0, -4) ∈ closedFourGeometry.circuit := by
    simp [closedFourGeometry, closedFourCircuit, outerDiamondCircuit]
  have hs := hh.2 (⟨(0, -4), hz6⟩ : (closedSixGeometry.enclosed : Set (ℤ × ℤ))) hzc
  rw [closedFour_childLevel_reference] at hs
  rw [← hγeligible.2.2 (0, -4) hzγ, extended_initial_of_mem h hz6]
  exact hs

/-- The actual initial carrier used in the client. -/
abbrev SixInitial := Height01 closedSixGeometry.enclosed

/-- The fibre of the genuine revealed radius-four observation. -/
abbrev SixRevealedFiber := RevealedFiber closedSixGeometry closedFourGeometry
  outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
  sixConeInitialHeight closedFour_child_initial

/-- The remaining free child carrier, at the literal computed child level. -/
abbrev SixChildInterior := InteriorExtension closedFourGeometry closedFourAnchor
  (childLevel closedSixGeometry closedFourGeometry zero_even
    (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit sixConeInitialHeight) closedFour_child_initial)

@[instance_reducible] noncomputable instance sixInitialFintype : Fintype SixInitial :=
  height01Fintype (diamond 6) diamondSix_finiteSimplyConnected

noncomputable instance sixInitialNonempty : Nonempty SixInitial := ⟨sixConeInitialHeight⟩

@[instance_reducible] noncomputable instance sixRevealedFintype : Fintype SixRevealedFiber :=
  Subtype.fintype _

noncomputable instance sixRevealedNonempty : Nonempty SixRevealedFiber :=
  ⟨⟨sixConeInitialHeight, revealedOuterLoop_self closedSixGeometry closedFourGeometry
    outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
    sixConeInitialHeight closedFour_child_initial closedFour_revealedFiberStable⟩⟩

/-- The full observation-to-child equivalence specialized to the source client. -/
def sixRevealedLoopChildEquiv : SixRevealedFiber ≃ SixChildInterior :=
  revealedLoopChildEquiv closedSixGeometry closedFourGeometry outerSixAnchor
    outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
    closedFour_child_initial closedFourAnchor closedFourAnchor_circuit
    outerSixAnchor_not_mem_closedFour outerSix_circuit_avoids_closedFour
    closedFour_revealedFiberStable

@[instance_reducible] noncomputable instance sixChildFintype : Fintype SixChildInterior :=
  Fintype.ofEquiv SixRevealedFiber sixRevealedLoopChildEquiv

noncomputable instance sixChildNonempty : Nonempty SixChildInterior :=
  ⟨sixRevealedLoopChildEquiv (Classical.choice inferInstance)⟩

@[instance_reducible] noncomputable instance sixParentInteriorFintype :
    Fintype (InteriorExtension closedSixGeometry outerSixAnchor 0) :=
  Fintype.ofEquiv SixInitial
    (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit)

noncomputable instance sixParentInteriorNonempty :
    Nonempty (InteriorExtension closedSixGeometry outerSixAnchor 0) :=
  Nonempty.map
    (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit) inferInstance

instance sixInitialMeasurableSpace : MeasurableSpace SixInitial := ⊤
instance sixInitialMeasurableSingletonClass : MeasurableSingletonClass SixInitial :=
  ⟨fun _ => trivial⟩
instance sixRevealedMeasurableSpace : MeasurableSpace SixRevealedFiber := ⊤
instance sixRevealedMeasurableSingletonClass : MeasurableSingletonClass SixRevealedFiber :=
  ⟨fun _ => trivial⟩

/-- The initial uniform `0/1` law is definitionally transported to the uniform
parent interior law by the source carrier equivalence. -/
theorem sixCone_uniformHeight01Law_map_initialInterior :
    (uniformHeight01Law (diamond 6) diamondSix_finiteSimplyConnected).map
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit) =
      interiorUniformLaw closedSixGeometry outerSixAnchor 0 :=
  uniformHeight01Law_map_initialInteriorEquiv closedSixGeometry outerSixAnchor
    outerSixAnchor_circuit outerSix_initialBoundaryCircuit
    diamondSix_finiteSimplyConnected

/-- **Actual initial-law conditioning.** The source uniform height law on
`diamond 6`, conditioned on the genuine closed radius-four outermost-loop
observation, is exactly the uniform revealed fibre embedded in the initial
configuration space. -/
theorem sixCone_revealedLoopConditionedLaw_toMeasure :
    (revealedLoopConditionedLaw closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial).toMeasure =
      (uniformHeight01Law closedSixGeometry.enclosed
        diamondSix_finiteSimplyConnected).toMeasure[|
        {h | RevealedOuterLoop closedSixGeometry closedFourGeometry outerSixAnchor
          outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
          closedFour_child_initial h}] :=
  revealedLoopConditionedLaw_toMeasure closedSixGeometry closedFourGeometry
    outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
    diamondSix_finiteSimplyConnected sixConeInitialHeight closedFour_child_initial

/-- **Exact initial-to-child posterior.** After conditioning the actual initial
uniform law on the full outermost-loop observation, the unexplored radius-four
interior has precisely the existing normalized `InteriorExtension` law at the
computed integer level two. -/
theorem sixCone_revealedLoopPosterior_eq_interiorUniformLaw :
    revealedLoopPosterior closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial closedFourAnchor closedFourAnchor_circuit
      outerSixAnchor_not_mem_closedFour outerSix_circuit_avoids_closedFour
      closedFour_revealedFiberStable =
      interiorUniformLaw closedFourGeometry closedFourAnchor
        (childLevel closedSixGeometry closedFourGeometry zero_even
          (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
            outerSix_initialBoundaryCircuit sixConeInitialHeight)
          closedFour_child_initial) :=
  revealedLoopPosterior_eq_interiorUniformLaw closedSixGeometry closedFourGeometry
    outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
    sixConeInitialHeight closedFour_child_initial closedFourAnchor
    closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
    outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable

lemma closedFourAnchor_even : EvenVertex closedFourAnchor.1 := by
  norm_num [closedFourAnchor, EvenVertex, Int.even_iff]

lemma closedFourCircuit_even : ∀ z ∈ closedFourGeometry.circuit, EvenVertex z :=
  List.forall_iff_forall_mem.mp closedFour_simpleDiagonalLoop.even

/-- An alternating admissible child interior at exact boundary level two. -/
def alternatingTwoChild : InteriorExtension closedFourGeometry closedFourAnchor 2 :=
  alternatingInteriorExtension closedFourGeometry closedFourAnchor 2
    closedFourAnchor_even closedFourCircuit_even

/-- Its reflection about the same exact boundary level. -/
def reflectedAlternatingTwoChild : InteriorExtension closedFourGeometry closedFourAnchor 2 :=
  interiorReflection closedFourGeometry closedFourAnchor 2 alternatingTwoChild

/-- An odd vertex in the free child domain. -/
def oddChildPoint : (closedFourGeometry.enclosed : Set (ℤ × ℤ)) :=
  ⟨(1, 0), by norm_num [closedFourGeometry, mem_diamond]⟩

lemma alternatingTwoChild_odd_value : alternatingTwoChild.1.1 oddChildPoint = 3 := by
  change 2 + SquareIce.RaySpinka.FiniteHeight.height01 (1, 0) = 3
  norm_num [SquareIce.RaySpinka.FiniteHeight.height01, EvenVertex, Int.even_iff]

lemma reflectedAlternatingTwoChild_odd_value :
    reflectedAlternatingTwoChild.1.1 oddChildPoint = 1 := by
  change 2 * 2 - (2 + SquareIce.RaySpinka.FiniteHeight.height01 (1, 0)) = 1
  norm_num [SquareIce.RaySpinka.FiniteHeight.height01, EvenVertex, Int.even_iff]

/-- The remaining child experiment is not a one-point fibre. -/
theorem alternatingTwoChild_ne_reflected :
    alternatingTwoChild ≠ reflectedAlternatingTwoChild := by
  intro heq
  have hv := congrArg
    (fun h : InteriorExtension closedFourGeometry closedFourAnchor 2 =>
      h.1.1 oddChildPoint) heq
  rw [alternatingTwoChild_odd_value, reflectedAlternatingTwoChild_odd_value] at hv
  norm_num at hv

/-- Transport the two explicit level-two interiors to the literal computed
child-level carrier of the posterior theorem. -/
def levelTwoChildEquiv : InteriorExtension closedFourGeometry closedFourAnchor 2 ≃
    SixChildInterior := Equiv.cast (by
      change InteriorExtension closedFourGeometry closedFourAnchor 2 =
        InteriorExtension closedFourGeometry closedFourAnchor
          (childLevel closedSixGeometry closedFourGeometry zero_even
            (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
              outerSix_initialBoundaryCircuit sixConeInitialHeight)
            closedFour_child_initial)
      rw [closedFour_childLevel_reference])

/-- The actual posterior carrier contains at least two distinct admissible
source configurations. -/
theorem sixChildInterior_nontrivial :
    ∃ c₁ c₂ : SixChildInterior, c₁ ≠ c₂ := by
  refine ⟨levelTwoChildEquiv alternatingTwoChild,
    levelTwoChildEquiv reflectedAlternatingTwoChild, ?_⟩
  intro heq
  exact alternatingTwoChild_ne_reflected (levelTwoChildEquiv.injective heq)

end
end SquareIce.RaySpinka.InitialLoopPosterior.Client
