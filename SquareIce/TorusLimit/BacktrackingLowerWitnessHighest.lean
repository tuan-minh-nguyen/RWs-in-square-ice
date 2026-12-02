import SquareIce.TorusLimit.BacktrackingVerticalHighest

set_option warningAsError true

/-!
# Lower-witness vertical comparison for backtracking detours

The exponential vertical profile needs only one vertex of the removed arc below
all vertices of the retained upper arc. It does not need the whole removed arc
to lie below a common horizontal line. This generalization covers interlaced
vertical ranges, which occur for simple backtracking detours.

`LowerWitnessUpperDetour` is a combinatorial detour certificate. It is not a
definition of the DKKLM above-region and its use below does not supply the
remaining planar decomposition of an arbitrary competing crossing.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

open Components InfiniteVolume OrderedRectangleCrossings

noncomputable section

/-- One-sided vertical comparison: some lower-list vertex is strictly below a
level bounding the whole upper list from below. The lower list is otherwise
unconstrained. -/
def LowerWitnessBelow {α : Type*} (upper lower : List α) (height : α → ℤ)
    (y : ℤ) : Prop :=
  upper.Forall (fun v => y ≤ height v) ∧
    ∃ v ∈ lower, height v < y

/-- A lower witness gives the strict rank decrease without any upper bound on
vertical coordinates in the rest of the lower list. -/
theorem verticalAreaRank_lt_of_lowerWitness_lists
    {x : Lattice} {n : ℕ} {y : ℤ} {upper lower : List Lattice}
    (hyM : y ≤ verticalRankCeiling x n)
    (hw : LowerWitnessBelow upper lower Prod.snd y)
    (hstrictCeiling : ∀ v ∈ lower, v.2 < y → v.2 ≤ verticalRankCeiling x n)
    (hlength : upper.length < verticalRankBase x n) :
    verticalAreaRank x n upper < verticalAreaRank x n lower := by
  let B := verticalRankBase x n
  let K := B ^ (verticalRankCeiling x n - y).toNat
  have hB : 0 < B := verticalRankBase_pos x n
  have hK : 0 < K := Nat.pow_pos hB
  have hu (v : Lattice) (hv : v ∈ upper) : verticalVertexWeight x n v ≤ K := by
    apply Nat.pow_le_pow_right hB
    apply Int.toNat_le_toNat
    exact sub_le_sub_left (List.forall_iff_forall_mem.mp hw.1 v hv) _
  have husum : verticalAreaRank x n upper ≤ upper.length * K := by
    calc
      verticalAreaRank x n upper ≤ (upper.map (fun _ => K)).sum :=
        List.sum_le_sum hu
      _ = upper.length * K := by simp
  obtain ⟨v, hvlower, hvy⟩ := hw.2
  have hvM : v.2 ≤ verticalRankCeiling x n := hstrictCeiling v hvlower hvy
  have hexp : (verticalRankCeiling x n - y).toNat + 1 ≤
      (verticalRankCeiling x n - v.2).toNat := by
    have hc := Int.toNat_of_nonneg (show 0 ≤ verticalRankCeiling x n - y by omega)
    have hc' := Int.toNat_of_nonneg
      (show 0 ≤ verticalRankCeiling x n - v.2 by omega)
    omega
  have hvweight : B * K ≤ verticalVertexWeight x n v := by
    calc
      B * K = K * B := Nat.mul_comm _ _
      _ = B ^ ((verticalRankCeiling x n - y).toNat + 1) := (pow_succ B _).symm
      _ ≤ B ^ (verticalRankCeiling x n - v.2).toNat :=
        Nat.pow_le_pow_right hB hexp
      _ = verticalVertexWeight x n v := rfl
  have hvsum : verticalVertexWeight x n v ≤ verticalAreaRank x n lower := by
    apply List.single_le_sum (fun a ha => Nat.zero_le a)
    exact List.mem_map_of_mem (f := verticalVertexWeight x n) hvlower
  have hBK : B * K ≤ verticalAreaRank x n lower := hvweight.trans hvsum
  have hulen : upper.length * K < B * K := (Nat.mul_lt_mul_right hK).mpr hlength
  exact husum.trans_lt (hulen.trans_le hBK)

namespace UpperContactDetour

variable {upper lower : List Lattice}

/-- Lower-witness form of separation on the two arcs of a contact detour. -/
def HasLowerWitness (d : UpperContactDetour upper lower) (y : ℤ) : Prop :=
  (d.left :: (d.upperPrefix ++ [d.right])).Forall (fun v => y ≤ v.2) ∧
    ∃ v ∈ d.lowerPrefix, v.2 < y

/-- The old horizontal-separation certificate supplies the new weaker one. -/
theorem HasLowerWitness.of_separatedBelow (d : UpperContactDetour upper lower)
    {y : ℤ} (hs : d.SeparatedBelow y) : d.HasLowerWitness y :=
  ⟨hs.1, hs.2.2.1⟩

/-- Strict vertical-rank decrease for an interlaced contact detour. -/
theorem verticalAreaRank_replacement_lt_of_lowerWitness
    (d : UpperContactDetour upper lower)
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ} {i : ℕ}
    {y : ℤ}
    (hp : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i lower)
    (hs : d.HasLowerWitness y) :
    verticalAreaRank x n d.replacement < verticalAreaRank x n lower := by
  obtain ⟨zp, hpCross, hi⟩ := hp.1
  obtain ⟨zq, hqCross, _⟩ := hq.1
  obtain ⟨wp, hphead, hplast, hpstart, hpend, hpsupp, hpsigned⟩ := hpCross
  obtain ⟨wq, hqhead, hqlast, hqstart, hqend, hqsupp, hqsigned⟩ := hqCross
  have hz : zq = zp := by
    apply Option.some.inj
    calc
      some zq = lower.head? := hqhead.symm
      _ = upper.head? := d.head?_replacement.2.symm
      _ = some zp := hphead
  subst zq
  have hyM : y ≤ verticalRankCeiling x n := by
    have hyl : y ≤ d.left.2 := List.forall_iff_forall_mem.mp hs.1 d.left (by simp)
    exact hyl.trans (vertices_le_verticalRankCeiling
      ⟨wp, hphead, hplast, hpstart, hpend, hpsupp, hpsigned⟩
      d.left d.mem_upper_left)
  have hshort : (d.left :: (d.upperPrefix ++ [d.right])).length <
      verticalRankBase x n := by
    have hsub : (d.left :: (d.upperPrefix ++ [d.right])).length ≤ upper.length := by
      have hlen := congrArg List.length d.upper_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega
    exact hsub.trans_lt (length_lt_verticalRankBase_of_crossing
      ⟨wp, hphead, hplast, hpstart, hpend, hpsupp, hpsigned⟩ hp.2)
  have hltArc : verticalAreaRank x n
      (d.left :: (d.upperPrefix ++ [d.right])) <
      verticalAreaRank x n (d.lowerPrefix ++ [d.right]) := by
    apply verticalAreaRank_lt_of_lowerWitness_lists hyM _ _ hshort
    · refine ⟨hs.1, ?_⟩
      obtain ⟨v, hv, hvy⟩ := hs.2
      exact ⟨v, List.mem_append_left _ hv, hvy⟩
    · intro v hv hvy
      apply vertices_le_verticalRankCeiling
        ⟨wq, hqhead, hqlast, hqstart, hqend, hqsupp, hqsigned⟩
      rcases List.mem_append.mp hv with hvpre | hvright
      · exact d.mem_lower_of_mem_lowerPrefix hvpre
      · have hvr : v = d.right := List.mem_singleton.mp hvright
        subst v
        have hright : d.right ∈
            (d.commonPrefix ++ d.left :: d.lowerPrefix) ++
              d.right :: d.lowerSuffix := by simp
        exact Eq.mp (congrArg (fun l : List Lattice => d.right ∈ l)
          d.lower_splice_eq) hright
  simp only [replacement, d.lower_eq, verticalAreaRank_append, verticalAreaRank_cons]
  simp only [verticalAreaRank_append, verticalAreaRank_cons] at hltArc ⊢
  omega

end UpperContactDetour

/-- One-step upper improvement with only a lower witness, allowing the two
arcs' vertical ranges to interlace. -/
def LowerWitnessUpperDetour (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (dir : Fin 4) (sign : ℤ) (i : ℕ) (lower raised : List Lattice) : Prop :=
  ∃ (upper : List Lattice) (d : UpperContactDetour upper lower) (y : ℤ),
    d.replacement = raised ∧ d.HasLowerWitness y ∧
      SelfAvoidingPathCrossingAtStartIndex h x n dir sign i upper

/-- The previously accepted horizontal detours are included in the enlarged
class, but the converse is false in the client module. -/
theorem LowerWitnessUpperDetour.of_separatedUpperDetour
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ} {i : ℕ}
    {lower raised : List Lattice}
    (hr : SeparatedUpperDetour h x n dir sign i lower raised) :
    LowerWitnessUpperDetour h x n dir sign i lower raised := by
  obtain ⟨upper, d, y, heq, hs, hp⟩ := hr
  exact ⟨upper, d, y, heq, UpperContactDetour.HasLowerWitness.of_separatedBelow d hs, hp⟩

/-- Every lower-witness improvement strictly lowers the global rank. -/
theorem verticalAreaRank_lt_of_lowerWitnessUpperDetour
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ} {i : ℕ}
    {lower raised : List Lattice}
    (hr : LowerWitnessUpperDetour h x n dir sign i lower raised)
    (hq : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i lower) :
    verticalAreaRank x n raised < verticalAreaRank x n lower := by
  obtain ⟨upper, d, y, rfl, hs, hp⟩ := hr
  exact d.verticalAreaRank_replacement_lt_of_lowerWitness hp hq hs

/-- The global minimum is terminal for the enlarged detour class. -/
theorem not_lowerWitnessUpperDetour_verticalHighestCrossing
    (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (dir : Fin 4) (sign : ℤ) (i : ℕ)
    (hne : (eligibleSelfAvoidingBoxPaths h x n dir sign i).Nonempty)
    {raised : List Lattice}
    (hr : LowerWitnessUpperDetour h x n dir sign i
      (verticalHighestCrossing h x n dir sign i hne) raised) : False := by
  obtain ⟨upper, d, y, rfl, hs, hp⟩ := hr
  have hspec := verticalHighestCrossing_spec h x n dir sign i hne
  have hlt := d.verticalAreaRank_replacement_lt_of_lowerWitness hp hspec hs
  have hmin := verticalHighestCrossing_min h x n dir sign i hne
    (d.selfAvoidingPathCrossingAtStartIndex_replacement hp hspec)
  omega

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
