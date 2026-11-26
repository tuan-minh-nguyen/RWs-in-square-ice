/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.TorusLimit.FlatFamilyRemoteSigns

/-!
# Concrete clients of the arbitrary flat-family sign law

The eight-torus carries three explicit odd flat centres with distinct residue
classes.  The flat-odd configuration is therefore a genuine member of the
three-component sector, and all eight physical sign vectors occur.  The finite
probability formula has factor `1/8`, not an assumed product law.

A separate compatibility check identifies the `Bool`-indexed family events with
the previously formalized two-flat-star events and recovers its factor `1/4`.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FlatStar

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Three odd centres, separated on the eight-torus. -/
def threeFlatSeeds : Fin 3 → Lattice := ![(1, 0), (3, 0), (5, 0)]

lemma threeFlatSeeds_odd (i : Fin 3) : OddFace (threeFlatSeeds i) := by
  fin_cases i
  · exact ⟨0, by norm_num [threeFlatSeeds]⟩
  · exact ⟨1, by norm_num [threeFlatSeeds]⟩
  · exact ⟨2, by norm_num [threeFlatSeeds]⟩

lemma threeFlatSeeds_injective : Function.Injective threeFlatSeeds := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [threeFlatSeeds]

lemma threeFlatSeeds_separated_eight : Pairwise (fun i j =>
    vertexMod 8 (threeFlatSeeds i) ≠ vertexMod 8 (threeFlatSeeds j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [threeFlatSeeds, vertexMod] <;> decide

/-- The actual flat-odd zero-winding configuration inhabits the three-family
sector, so the subsequent sign calculation is not over an empty carrier. -/
theorem nonempty_threeFlatFamily_eight : Nonempty (FlatFamilyEnvironment 8 threeFlatSeeds) := by
  have h := nonempty_flatFamilyEnvironment_flatOdd 4 threeFlatSeeds
    threeFlatSeeds_odd (by simpa using threeFlatSeeds_separated_eight)
  simpa using h

/-- Every one of the eight complete physical sign assignments is realized by
actual zero-winding configurations on the eight-torus. -/
theorem exists_threeFlatFamily_sign_eight (s : Fin 3 → Bool) :
    ∃ ω : FlatFamilyEnvironment 8 threeFlatSeeds,
      PhysicalFamilySignsAt (zeroWindingHeight ω.1).1.1 threeFlatSeeds = s := by
  let _ : Nonempty (FlatFamilyEnvironment 8 threeFlatSeeds) := nonempty_threeFlatFamily_eight
  exact exists_flatFamily_sign 8 threeFlatSeeds s

/-- A nonconstant alternating sign vector used as an explicit realization
client. -/
def alternatingThreeSigns : Fin 3 → Bool := ![true, false, true]

theorem exists_threeFlatFamily_alternatingSigns_eight :
    ∃ ω : FlatFamilyEnvironment 8 threeFlatSeeds,
      PhysicalFamilySignsAt (zeroWindingHeight ω.1).1.1 threeFlatSeeds =
        alternatingThreeSigns :=
  exists_threeFlatFamily_sign_eight alternatingThreeSigns

/-- The finite three-family law has the exact numerical factor `1/8`. -/
theorem measureReal_zeroWinding_eight_threeFlatSigned (s : Fin 3 → Bool) :
    (zeroWindingProbability 3 : Measure Environment).real
        (FiniteFlatFamilySignedEvent 8 threeFlatSeeds s) =
      (1 / 8 : ℝ) * (zeroWindingProbability 3 : Measure Environment).real
        (FiniteFlatFamilyEvent 8 threeFlatSeeds) := by
  change (zeroWindingFiniteVolumeMeasure (2 * (3 + 1))).real
      (FiniteFlatFamilySignedEvent 8 threeFlatSeeds s) =
    (1 / 8 : ℝ) * (zeroWindingFiniteVolumeMeasure (2 * (3 + 1))).real
      (FiniteFlatFamilyEvent 8 threeFlatSeeds)
  rw [measureReal_zeroWinding_finiteFlatFamilySigned_eq]
  norm_num

/-- Boolean indexing used to compare with the original two-star API. -/
def pairFlatSeeds (x y : Lattice) : Bool → Lattice := fun i => if i then x else y

lemma flatFamilyEvent_pair (x y : Lattice) :
    FlatFamilyEvent (pairFlatSeeds x y) = FlatPairEvent x y := by
  ext ω
  change (∀ i : Bool, FlatStarAt (normalizedHeight ω) (if i then x else y)) ↔
    FlatPairAtHeight (normalizedHeight ω) x y
  constructor
  · intro h
    exact ⟨by simpa using h true, by simpa using h false⟩
  · rintro ⟨hx, hy⟩ i
    cases i
    · simpa using hy
    · simpa using hx

lemma flatFamilySignedEvent_pair (x y : Lattice) (s : Bool → Bool) :
    FlatFamilySignedEvent (pairFlatSeeds x y) s = FlatSignedEvent x y s := by
  ext ω
  change (FlatFamilyAt (normalizedHeight ω) (pairFlatSeeds x y) ∧
      PhysicalFamilySignsAt (normalizedHeight ω) (pairFlatSeeds x y) = s) ↔
    FlatSignedAtHeight (normalizedHeight ω) x y s
  rw [show FlatFamilyAt (normalizedHeight ω) (pairFlatSeeds x y) ↔
      FlatPairAtHeight (normalizedHeight ω) x y by
    change ω ∈ FlatFamilyEvent (pairFlatSeeds x y) ↔ ω ∈ FlatPairEvent x y
    rw [flatFamilyEvent_pair]]
  rfl

/-- The arbitrary-family cluster theorem specializes to the existing physical
quarter law, with identical events and sign functions. -/
theorem flatFamily_pair_cluster_quarter
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    {x y : Lattice} (hxy : x ≠ y) (s : Bool → Bool) :
    (π : Measure Environment).real (FlatFamilySignedEvent (pairFlatSeeds x y) s) =
      (1 / 4 : ℝ) * (π : Measure Environment).real (FlatFamilyEvent (pairFlatSeeds x y)) := by
  have hinj : Function.Injective (pairFlatSeeds x y) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [pairFlatSeeds]
  rw [measureReal_flatFamilySigned_eq_of_zeroWinding_cluster hφ hlim _ hinj]
  norm_num

end

end SquareIce.TorusLimit.FlatStar
