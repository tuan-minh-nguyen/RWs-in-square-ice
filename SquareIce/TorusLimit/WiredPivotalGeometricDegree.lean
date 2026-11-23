import SquareIce.TorusLimit.WiredPivotalMatching

/-!
# Geometric degree of the old/new pivotal conflict graph

A `PivotalFibre` changes a profile at exactly one site. Its old height at
that site is zero, its new height there is two, and all other heights agree.
Consequently a fibre with a prescribed old (or new) profile is determined by
its site. The two key classes in a closed conflict neighbourhood therefore
inject into the vertex set, and their intersection contains the centre fibre.
This gives the finite-volume geometric input

  `cutArmConflictDegree + 1 ≤ 2 * n * n`.

No arm-tail, coverage, uniform-degree, or exploration hypothesis is used.
The public-source inspection behind the neighbourhood/union counting method is
recorded in `PROVENANCE.md`; this proof uses profile reconstruction rather
than the upstream lattice-box packing argument.
-/

open scoped BigOperators ENNReal Classical
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

set_option maxHeartbeats 1000000

namespace PivotalFibre

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)}

/-- The inserted profile is reconstructed from the old profile and site:
its centre is two and every other value is the old value. -/
lemma new_eq_of_old_eq_site_eq {f g : PivotalFibre n B}
    (hold : f.old = g.old) (hsite : f.site = g.site) : f.new = g.new := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : vertexMod n x = f.site
  · have hxg : vertexMod n x = g.site := hx.trans hsite
    calc
      f.new.1.1.1 x = torusHeightAt f.new.1 (vertexMod n x) :=
        (torusHeightAt_vertexMod f.new.1 x).symm
      _ = torusHeightAt f.new.1 f.site := by rw [hx]
      _ = 2 := f.new_site_eq_two
      _ = torusHeightAt g.new.1 g.site := g.new_site_eq_two.symm
      _ = torusHeightAt g.new.1 (vertexMod n x) := by rw [hxg]
      _ = g.new.1.1.1 x := torusHeightAt_vertexMod g.new.1 x
  · have hxg : vertexMod n x ≠ g.site := fun h => hx (h.trans hsite.symm)
    calc
      f.new.1.1.1 x = torusHeightAt f.new.1 (vertexMod n x) :=
        (torusHeightAt_vertexMod f.new.1 x).symm
      _ = torusHeightAt f.old.1 (vertexMod n x) := f.insertion.eq_of_ne _ hx
      _ = torusHeightAt g.old.1 (vertexMod n x) := by rw [hold]
      _ = torusHeightAt g.new.1 (vertexMod n x) := (g.insertion.eq_of_ne _ hxg).symm
      _ = g.new.1.1.1 x := torusHeightAt_vertexMod g.new.1 x

/-- The old profile is reconstructed from the new profile and site:
its centre is zero and every other value is the new value. -/
lemma old_eq_of_new_eq_site_eq {f g : PivotalFibre n B}
    (hnew : f.new = g.new) (hsite : f.site = g.site) : f.old = g.old := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : vertexMod n x = f.site
  · have hxg : vertexMod n x = g.site := hx.trans hsite
    calc
      f.old.1.1.1 x = torusHeightAt f.old.1 (vertexMod n x) :=
        (torusHeightAt_vertexMod f.old.1 x).symm
      _ = torusHeightAt f.old.1 f.site := by rw [hx]
      _ = 0 := f.insertion.old_zero
      _ = torusHeightAt g.old.1 g.site := g.insertion.old_zero.symm
      _ = torusHeightAt g.old.1 (vertexMod n x) := by rw [hxg]
      _ = g.old.1.1.1 x := torusHeightAt_vertexMod g.old.1 x
  · have hxg : vertexMod n x ≠ g.site := fun h => hx (h.trans hsite.symm)
    calc
      f.old.1.1.1 x = torusHeightAt f.old.1 (vertexMod n x) :=
        (torusHeightAt_vertexMod f.old.1 x).symm
      _ = torusHeightAt f.new.1 (vertexMod n x) := (f.insertion.eq_of_ne _ hx).symm
      _ = torusHeightAt g.new.1 (vertexMod n x) := by rw [hnew]
      _ = torusHeightAt g.old.1 (vertexMod n x) := g.insertion.eq_of_ne _ hxg
      _ = g.old.1.1.1 x := torusHeightAt_vertexMod g.old.1 x

/-- Old profile and site form an injective key for actual pivotal fibres. -/
lemma eq_of_old_eq_site_eq {f g : PivotalFibre n B}
    (hold : f.old = g.old) (hsite : f.site = g.site) : f = g := by
  apply pivotalFibreKey_injective
  exact Prod.ext hold (Prod.ext (new_eq_of_old_eq_site_eq hold hsite) hsite)

/-- New profile and site also form an injective key for actual pivotal fibres. -/
lemma eq_of_new_eq_site_eq {f g : PivotalFibre n B}
    (hnew : f.new = g.new) (hsite : f.site = g.site) : f = g := by
  apply pivotalFibreKey_injective
  exact Prod.ext (old_eq_of_new_eq_site_eq hnew hsite) (Prod.ext hnew hsite)

end PivotalFibre

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)} {ι : Type*}

/-- At a fixed old profile, an injective family of pivotal fibres has at most
one member per torus vertex. -/
lemma card_filter_pivotalFibre_old_le (f : ι → PivotalFibre n B)
    (hf : Function.Injective f) (S : Finset ι) (ξ : NonnegativeTorusHeight n) :
    (S.filter fun i => (f i).old = ξ).card ≤ Fintype.card (Vertex n) := by
  classical
  let T := S.filter fun i => (f i).old = ξ
  have hcard : T.card ≤ (Finset.univ : Finset (Vertex n)).card := by
    apply Finset.card_le_card_of_injOn (fun i => (f i).site)
    · intro i _hi
      exact Finset.mem_univ _
    · intro i hi j hj hij
      have hi' : i ∈ T := hi
      have hj' : j ∈ T := hj
      apply hf
      apply PivotalFibre.eq_of_old_eq_site_eq
      · exact ((Finset.mem_filter.1 hi').2.trans (Finset.mem_filter.1 hj').2.symm)
      · exact hij
  simpa [T] using hcard

/-- At a fixed new profile, an injective family of pivotal fibres has at most
one member per torus vertex. -/
lemma card_filter_pivotalFibre_new_le (f : ι → PivotalFibre n B)
    (hf : Function.Injective f) (S : Finset ι) (ξ : NonnegativeTorusHeight n) :
    (S.filter fun i => (f i).new = ξ).card ≤ Fintype.card (Vertex n) := by
  classical
  let T := S.filter fun i => (f i).new = ξ
  have hcard : T.card ≤ (Finset.univ : Finset (Vertex n)).card := by
    apply Finset.card_le_card_of_injOn (fun i => (f i).site)
    · intro i _hi
      exact Finset.mem_univ _
    · intro i hi j hj hij
      have hi' : i ∈ T := hi
      have hj' : j ∈ T := hj
      apply hf
      apply PivotalFibre.eq_of_new_eq_site_eq
      · exact ((Finset.mem_filter.1 hi').2.trans (Finset.mem_filter.1 hj').2.symm)
      · exact hij
  simpa [T] using hcard

/-- Exact overlap-aware neighbourhood charge. The old-key and new-key
classes each have at most `card (Vertex n)` elements and both contain `i`. -/
lemma conflict_filter_card_add_one_le (f : ι → PivotalFibre n B)
    (hf : Function.Injective f) (S : Finset ι) {i : ι} (hi : i ∈ S) :
    (S.filter fun j => FibreKeyConflict (fun k => (f k).old)
      (fun k => (f k).new) i j).card + 1 ≤ 2 * Fintype.card (Vertex n) := by
  classical
  let O := S.filter fun j => (f j).old = (f i).old
  let N := S.filter fun j => (f j).new = (f i).new
  have hsub : (S.filter fun j => FibreKeyConflict (fun k => (f k).old)
      (fun k => (f k).new) i j) ⊆ O ∪ N := by
    intro j hj
    have hj' := Finset.mem_filter.1 hj
    rcases hj'.2 with hjold | hjnew
    · apply Finset.mem_union.2
      exact Or.inl (Finset.mem_filter.2 ⟨hj'.1, hjold.symm⟩)
    · apply Finset.mem_union.2
      exact Or.inr (Finset.mem_filter.2 ⟨hj'.1, hjnew.symm⟩)
  have hiO : i ∈ O := by simp [O, hi]
  have hiN : i ∈ N := by simp [N, hi]
  have hinter : 1 ≤ (O ∩ N).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_inter.2 ⟨hiO, hiN⟩⟩
  have hO : O.card ≤ Fintype.card (Vertex n) := by
    simpa [O] using card_filter_pivotalFibre_old_le f hf S (f i).old
  have hN : N.card ≤ Fintype.card (Vertex n) := by
    simpa [N] using card_filter_pivotalFibre_new_le f hf S (f i).new
  have hunion := Finset.card_union_add_card_inter O N
  have hcard := Finset.card_le_card hsub
  omega

/-- The actual old/new pivotal conflict degree has a geometric quadratic
volume bound. The `+1` form retains the overlap of the two key classes. -/
theorem fibreConflictDegree_pivotal_add_one_le (f : ι → PivotalFibre n B)
    (hf : Function.Injective f) (S : Finset ι) :
    fibreConflictDegree (fun i => (f i).old) (fun i => (f i).new) S + 1 ≤
      2 * Fintype.card (Vertex n) := by
  classical
  unfold fibreConflictDegree
  have hV : 0 < Fintype.card (Vertex n) := Fintype.card_pos
  have hsup : S.sup (fun i => (S.filter fun j =>
      FibreKeyConflict (fun k => (f k).old) (fun k => (f k).new) i j).card) ≤
      2 * Fintype.card (Vertex n) - 1 := by
    apply Finset.sup_le
    intro i hi
    have h := conflict_filter_card_add_one_le f hf S hi
    omega
  omega

/-- There are exactly `n * n` vertices on the square `n`-torus. -/
lemma fintypeCard_vertex (n : ℕ) [NeZero n] : Fintype.card (Vertex n) = n * n := by
  simp

/-- The eligible cut-arm conflict degree has the explicit scale-sensitive
bound `degree + 1 ≤ 2 * n * n`. -/
theorem cutArmConflictDegree_add_one_le_two_mul_sq {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmConflictDegree B seed R r m + 1 ≤ 2 * n * n := by
  let f : CutArmCandidate n B seed R r m → PivotalFibre n B := fun x => x.1
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  have h := fibreConflictDegree_pivotal_add_one_le f hf Finset.univ
  simpa [cutArmConflictDegree, fintypeCard_vertex, Nat.mul_assoc, f] using h

/-- Equivalent truncated-subtraction form of the cut-arm bound. -/
theorem cutArmConflictDegree_le_two_mul_sq_sub_one {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmConflictDegree B seed R r m ≤ 2 * n * n - 1 := by
  have h := cutArmConflictDegree_add_one_le_two_mul_sq B seed R r m
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hsq : 1 ≤ n * n := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne n) (NeZero.ne n))
  omega

/-- Coarser cast-friendly form used in the probability estimate. -/
theorem cutArmConflictDegree_le_two_mul_sq {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmConflictDegree B seed R r m ≤ 2 * n * n := by
  have h := cutArmConflictDegree_add_one_le_two_mul_sq B seed R r m
  omega

/-- **Consumed geometric probability estimate.** The old exact-degree loss
in the candidate-charge estimate is replaced by the explicit torus-volume
factor `2 * n * n`. -/
theorem two_mul_cutArmCandidateCharge_le_geometric_mul_probability
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    2 * cutArmCandidateCharge B seed R r m ≤
      ((2 * n * n : ℕ) : ℝ) * cutArmProbability B seed R r m := by
  have hdegreeNat := cutArmConflictDegree_le_two_mul_sq B seed R r m
  have hdegree : (cutArmConflictDegree B seed R r m : ℝ) ≤
      ((2 * n * n : ℕ) : ℝ) := by exact_mod_cast hdegreeNat
  have hprob : 0 ≤ cutArmProbability B seed R r m := by
    unfold cutArmProbability
    apply integral_nonneg
    intro ω
    simp only [Pi.zero_apply]
    split_ifs <;> norm_num
  calc
    2 * cutArmCandidateCharge B seed R r m ≤
        (cutArmConflictDegree B seed R r m : ℝ) *
          cutArmProbability B seed R r m :=
      two_mul_cutArmCandidateCharge_le_degree_mul_probability B seed R r m
    _ ≤ ((2 * n * n : ℕ) : ℝ) * cutArmProbability B seed R r m :=
      mul_le_mul_of_nonneg_right hdegree hprob

end
end SquareIce.TorusLimit
