import SquareIce.TorusLimit.VerticalHighestBelowClient

set_option warningAsError true

/-!
# Infinite path-list multiplicity blocks an unweighted probability recursion

`VerticalHighestBelow` deliberately selects an original list, while its
geometric object is the finite vertex footprint.  Appending a backtracking
round trip to a crossing preserves every crossing datum and the footprint,
but strictly increases the length of the list.  Thus a fixed geometric
history generally has infinitely many actual representative lists.

We make this precise on the greatest footprint of the existing normalized
square-ice client.  The resulting infinite type of genuine representatives
cannot carry a PMF assigning one common mass to every list.  Consequently a
probability recursion must be indexed by footprints or configuration fibres,
with their actual masses, not by equally weighted arbitrary-backtracking
lists.  This refutes only that list-uniform route; it does not assert path
stability or refute a correctly weighted footprint/configuration recursion.
-/

open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.PathListProbability

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Client

/-- Append another genuine round trip after the last vertex of `clientHigh`.
The two added vertices were already present in `clientHigh`. -/
def clientHighLoopFamily : ℕ → List Lattice
  | 0 => clientHigh
  | n + 1 => clientHighLoopFamily n ++ [(3, 5), (4, 4)]

@[simp] theorem clientHighLoopFamily_zero : clientHighLoopFamily 0 = clientHigh := rfl

theorem clientHighLoopFamily_succ (n : ℕ) :
    clientHighLoopFamily (n + 1) = clientHighLoopFamily n ++ [(3, 5), (4, 4)] := rfl

lemma clientHighLoopFamily_head (n : ℕ) :
    (clientHighLoopFamily n).head? = some (2, 2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [clientHighLoopFamily_succ, List.head?_append, ih]

lemma clientHighLoopFamily_getLast (n : ℕ) :
    (clientHighLoopFamily n).getLast? = some (4, 4) := by
  cases n with
  | zero => decide
  | succ n => simp [clientHighLoopFamily_succ]

lemma mem_clientHighLoopFamily_iff {v : Lattice} {n : ℕ} :
    v ∈ clientHighLoopFamily n ↔ v ∈ clientHigh := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [clientHighLoopFamily_succ, List.mem_append, ih]
      constructor
      · rintro (hv | hv)
        · exact hv
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> decide
      · exact Or.inl

lemma clientHighLoopFamily_chain (n : ℕ) :
    (clientHighLoopFamily n).IsChain DiagonalAdjacent := by
  induction n with
  | zero =>
      exact clientHigh_signed.2.imp (by intro u v huv; exact huv.1)
  | succ n ih =>
      apply ih.append
      · norm_num [List.isChain_cons_cons, DiagonalAdjacent]
      · rw [clientHighLoopFamily_getLast]
        intro x hx y hy
        simp only [Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst x
        subst y
        norm_num [DiagonalAdjacent]

/-- Every iterate is an actual positive signed-agreement path on the same
finite-spin height. -/
lemma clientHighLoopFamily_signed (n : ℕ) :
    SignedAgreementPath clientHeight 1 (clientHighLoopFamily n) := by
  apply client_signed_of_chain
  · intro v hv
    exact evenFace_mem_signedAgreementPath clientHigh_signed
      (mem_clientHighLoopFamily_iff.mp hv)
  · intro v hv
    exact evenSpin_mem_signedAgreementPath clientHigh_signed
      (mem_clientHighLoopFamily_iff.mp hv)
  · exact clientHighLoopFamily_chain n

lemma clientHighLoopFamily_crossesFromOnPath (n : ℕ) :
    CrossesFromOnPath clientHeight 0 2 0 1 (2, 2) (clientHighLoopFamily n) := by
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ :=
    clientHigh_crossesFromOnPath
  refine ⟨(4, 4), clientHighLoopFamily_head n, clientHighLoopFamily_getLast n,
    ?_, ?_, ?_, clientHighLoopFamily_signed n⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    exact hsupp v (mem_clientHighLoopFamily_iff.mp hv)

/-- All iterates are genuine positive crossings below the same negative path
on the normalized actual square-ice state. -/
theorem clientHighLoopFamily_positiveCrossingBelow (n : ℕ) :
    PositiveCrossingBelow (normalizedHeight clientState) 0 2 clientNegative
      (clientHighLoopFamily n) := by
  rw [normalizedHeight_clientState]
  refine ⟨(2, 2), clientHighLoopFamily_crossesFromOnPath n, ?_⟩
  apply strictlyBelow_clientNegative_of_mem
  intro v hv
  exact mem_clientPositiveVertices_of_positiveCrossing clientHigh_positiveCrossingBelow v
    (mem_clientHighLoopFamily_iff.mp hv)

/-- Arbitrarily many round trips do not change the finite geometric history. -/
theorem pathFootprint_clientHighLoopFamily (n : ℕ) :
    pathFootprint (clientHighLoopFamily n) = pathFootprint clientHigh := by
  unfold pathFootprint
  congr 1
  ext v
  simp only [List.mem_toFinset, mem_clientHighLoopFamily_iff]

/-- The common footprint is greatest among all actual candidates in the
client, so every iterate has the vertical-maximality specification. -/
theorem clientHighLoopFamily_verticalMaximal (n : ℕ) {δ : List Lattice}
    (hδ : PositiveCrossingBelow (normalizedHeight clientState) 0 2 clientNegative δ)
    (_hle : VerticalDominated (clientHighLoopFamily n) δ) :
    VerticalDominated δ (clientHighLoopFamily n) := by
  rw [normalizedHeight_clientState] at hδ
  have hδhigh : VerticalDominated δ clientHigh := verticalDominated_clientHigh hδ
  intro v hv
  obtain ⟨w, hw, hvw, hle'⟩ := hδhigh v hv
  have hw' : w ∈ clientHighLoopFamily n := mem_clientHighLoopFamily_iff.mpr hw
  exact ⟨w, hw', hvw, hle'⟩

theorem clientHighLoopFamily_length (n : ℕ) :
    (clientHighLoopFamily n).length = clientHigh.length + 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [clientHighLoopFamily_succ, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega

/-- The representative histories are pairwise distinct, by their lengths. -/
theorem clientHighLoopFamily_injective : Function.Injective clientHighLoopFamily := by
  intro m n hmn
  have hlen := congrArg List.length hmn
  simp only [clientHighLoopFamily_length] at hlen
  omega

/-- All actual lists representing the same greatest geometric crossing history
on the normalized square-ice client. -/
def HighFootprintRepresentative : Type :=
  {γ : List Lattice //
    PositiveCrossingBelow (normalizedHeight clientState) 0 2 clientNegative γ ∧
      pathFootprint γ = pathFootprint clientHigh ∧
      ∀ δ : List Lattice,
        PositiveCrossingBelow (normalizedHeight clientState) 0 2 clientNegative δ →
          VerticalDominated γ δ → VerticalDominated δ γ}

/-- The explicit backtracking iterates sit inside that complete eligible-history fibre. -/
def highFootprintRepresentative (n : ℕ) : HighFootprintRepresentative :=
  ⟨clientHighLoopFamily n, clientHighLoopFamily_positiveCrossingBelow n,
    pathFootprint_clientHighLoopFamily n, by
      intro δ hδ hle
      exact clientHighLoopFamily_verticalMaximal n hδ hle⟩

lemma highFootprintRepresentative_injective :
    Function.Injective highFootprintRepresentative := by
  intro m n hmn
  apply clientHighLoopFamily_injective
  exact congrArg Subtype.val hmn

instance : Infinite HighFootprintRepresentative :=
  Infinite.of_injective highFootprintRepresentative highFootprintRepresentative_injective

/-- No infinite type admits a PMF whose every atom has the same mass.  In
particular, replacing `0` by a proposed positive list weight does not help. -/
theorem no_constant_pmf_on_infinite {α : Type*} [Infinite α] (p : PMF α) :
    ¬ ∃ c : ENNReal, ∀ a, p a = c := by
  rintro ⟨c, hc⟩
  by_cases hzero : c = 0
  · subst c
    have hsum := p.tsum_coe
    simp only [hc, tsum_zero] at hsum
    exact zero_ne_one hsum
  · have hsum := p.tsum_coe
    rw [tsum_congr hc, ENNReal.tsum_const_eq_top_of_ne_zero hzero] at hsum
    exact ENNReal.one_ne_top hsum.symm

/-- Precisely the false unweighted path-list recursion: one normalized law on
all actual representatives of a geometric history, with a common atomic mass. -/
def UnweightedPathHistoryRecursion : Prop :=
  ∃ p : PMF HighFootprintRepresentative, ∃ c : ENNReal, ∀ γ, p γ = c

/-- **Obstruction to list-uniform DKKLM recursion.**  The fixed greatest
footprint has infinitely many genuine normalized-height representatives, so
its would-be common-mass path-list law has no normalization. -/
theorem unweightedPathHistoryRecursion_false : ¬ UnweightedPathHistoryRecursion := by
  rintro ⟨p, c, hc⟩
  exact no_constant_pmf_on_infinite p ⟨c, hc⟩

end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.PathListProbability
