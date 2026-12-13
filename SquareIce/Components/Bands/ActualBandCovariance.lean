import SquareIce.Components.Geometry.ComponentTranslation
import SquareIce.Components.Bands.ActualComponentBandBridge

/-!
# Reindexing and even translation of actual component bands

A marked seed is geometric data, so translation does not preserve an arbitrary
fixed `ActualBandData` family.  This file proves the strongest direct covariance
without that false invariance premise.  If `B` and `C` are two actual families,
`e : ι ≃ κ` matches their markers, and `C.seed (e i) = B.seed i - z` for an even
`z`, then the literal signed same-scale values satisfy

`C.value x (translate z ω) = B.value (x + z) ω`.

Both `B` and `C` supply their own component-finiteness witnesses.  No finiteness
at a shifted seed in an unrelated environment is invented.  A separate theorem
reindexes the actual finite sums along any marker equivalence.  No fixed-family
invariance, odd-translation covariance, or global realization is claimed.
-/

open scoped BigOperators

namespace SquareIce
namespace ComponentBandBridge

open ComponentTranslation
open Components
open InfiniteVolume

noncomputable section

namespace ActualBandData

variable {ι κ : Type*}

lemma oddFace_sub_of_even {x z : Lattice} (hx : OddFace x) (hz : EvenFace z) :
    OddFace (x - z) := by
  apply (oddFace_add_iff (x := x - z) hz).1
  simpa only [sub_add_cancel] using hx

/-- Reindex the markers of an actual band by an equivalence. -/
def reindex (B : ActualBandData ι) (e : κ ≃ ι) : ActualBandData κ where
  seed j := B.seed (e j)
  oddSeed j := B.oddSeed (e j)
  seed_injective := B.seed_injective.comp e.injective
  finiteComponent ω j := B.finiteComponent ω (e j)
  scale := B.scale

@[simp] lemma reindex_seed (B : ActualBandData ι) (e : κ ≃ ι) (j : κ) :
    (B.reindex e).seed j = B.seed (e j) := rfl

@[simp] lemma reindex_scale (B : ActualBandData ι) (e : κ ≃ ι) :
    (B.reindex e).scale = B.scale := rfl

/-- Reindexing maps the finite active fibre bijectively onto the original
active fibre. -/
lemma components_reindex (B : ActualBandData ι) (e : κ ≃ ι)
    (x : Lattice) (ω : Environment) :
    ((B.reindex e).components x ω).map e.toEmbedding = B.components x ω := by
  ext i
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    apply B.mem_components.mpr
    exact (B.reindex e).mem_components.mp hj
  · intro hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    apply (B.reindex e).mem_components.mpr
    have hi' := B.mem_components.mp hi
    simpa only [reindex_seed, reindex_scale, Equiv.apply_symm_apply] using hi'

/-- The literal signed band sum is unchanged by an equivalence of markers. -/
lemma value_reindex (B : ActualBandData ι) (e : κ ≃ ι)
    (x : Lattice) (ω : Environment) :
    (B.reindex e).value x ω = B.value x ω := by
  rw [(B.reindex e).value_eq_sum, B.value_eq_sum,
    ← B.components_reindex e x ω, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  rfl

/-- Matched markers give exactly corresponding active components after an even
translation.  The finiteness proof on the translated side is transported from
`C`; on the original side it comes independently from `B`. -/
lemma mem_components_translate_of_equiv
    (B : ActualBandData ι) (C : ActualBandData κ)
    (z : Lattice) (hz : EvenFace z) (e : ι ≃ κ)
    (hseed : ∀ i, C.seed (e i) = B.seed i - z)
    (hscale : C.scale = B.scale) (i : ι) (x : Lattice) (ω : Environment) :
    i ∈ B.components (x + z) ω ↔ e i ∈ C.components x (translate z ω) := by
  rw [B.mem_components, C.mem_components, hscale]
  simp only [hseed i]
  have hC : (complementComponent (normalizedHeight ω)
      ((B.seed i - z) + z)).Finite := by
    simpa only [sub_add_cancel] using B.finiteComponent ω i
  have hCt : (complementComponent (normalizedHeight (translate z ω))
      (B.seed i - z)).Finite := by
    rw [← hseed i]
    exact C.finiteComponent (translate z ω) (e i)
  have hp := sameScale_predicate_normalizedHeight_translate
    ω hz (B.seed i - z) x hC hCt B.scale
  simpa only [sub_add_cancel] using hp.symm

/-- The active finsets themselves correspond under the marker equivalence. -/
lemma components_translate_of_equiv
    (B : ActualBandData ι) (C : ActualBandData κ)
    (z : Lattice) (hz : EvenFace z) (e : ι ≃ κ)
    (hseed : ∀ i, C.seed (e i) = B.seed i - z)
    (hscale : C.scale = B.scale) (x : Lattice) (ω : Environment) :
    (B.components (x + z) ω).map e.toEmbedding =
      C.components x (translate z ω) := by
  ext j
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (mem_components_translate_of_equiv B C z hz e hseed hscale i x ω).mp hi
  · intro hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    apply (mem_components_translate_of_equiv B C z hz e hseed hscale
      (e.symm j) x ω).mpr
    simpa only [Equiv.apply_symm_apply] using hj

/-- Exact covariance of an individual signed component summand. -/
lemma signedSummand_translate_of_equiv
    (B : ActualBandData ι) (C : ActualBandData κ)
    (z : Lattice) (hz : EvenFace z) (e : ι ≃ κ)
    (hseed : ∀ i, C.seed (e i) = B.seed i - z)
    (i : ι) (x : Lattice) (ω : Environment) :
    (oddSpin (normalizedHeight (translate z ω)) (C.seed (e i)) : ℝ) *
        (componentPotential (normalizedHeight (translate z ω)) (C.seed (e i))
          (C.finiteComponent (translate z ω) (e i)) x : ℝ) =
      (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
        (componentPotential (normalizedHeight ω) (B.seed i)
          (B.finiteComponent ω i) (x + z) : ℝ) := by
  simp only [hseed i]
  have hodd : OddFace (B.seed i - z) := by
    rw [← hseed i]
    exact C.oddSeed (e i)
  have hC : (complementComponent (normalizedHeight ω)
      ((B.seed i - z) + z)).Finite := by
    simpa only [sub_add_cancel] using B.finiteComponent ω i
  have hCt : (complementComponent (normalizedHeight (translate z ω))
      (B.seed i - z)).Finite := by
    rw [← hseed i]
    exact C.finiteComponent (translate z ω) (e i)
  have hs := oddSpin_mul_componentPotential_normalizedHeight_translate
    ω hz hodd hC hCt x
  simpa only [sub_add_cancel] using hs

/-- Literal signed-band covariance under an even displacement and explicit
reindexing of the marked seeds.  This does not assert that `C = B`. -/
lemma value_translate_of_equiv
    (B : ActualBandData ι) (C : ActualBandData κ)
    (z : Lattice) (hz : EvenFace z) (e : ι ≃ κ)
    (hseed : ∀ i, C.seed (e i) = B.seed i - z)
    (hscale : C.scale = B.scale) (x : Lattice) (ω : Environment) :
    C.value x (translate z ω) = B.value (x + z) ω := by
  rw [C.value_eq_sum, B.value_eq_sum,
    ← components_translate_of_equiv B C z hz e hseed hscale x ω, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  exact signedSummand_translate_of_equiv B C z hz e hseed i x ω

/-- A marker relabelling on the translated side can be folded into the same
covariance statement. -/
lemma value_translate_reindex
    (B : ActualBandData ι) (C : ActualBandData κ) {ρ : Type*}
    (z : Lattice) (hz : EvenFace z) (e : ι ≃ κ) (f : ρ ≃ κ)
    (hseed : ∀ i, C.seed (e i) = B.seed i - z)
    (hscale : C.scale = B.scale) (x : Lattice) (ω : Environment) :
    (C.reindex f).value x (translate z ω) = B.value (x + z) ω := by
  rw [C.value_reindex]
  exact value_translate_of_equiv B C z hz e hseed hscale x ω

end ActualBandData

end
end ComponentBandBridge
end SquareIce
