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
import SquareIce.Components.SingletonComponent
import SquareIce.TorusLimit.WiredRadiusWeakMoment

/-!
# Simultaneous singleton and radius statistics of flat sign families

The arbitrary-family physical sign law has an exact geometric application:
on every signed flat-family sector, all marked complementary components are
simultaneously singletons and their literal `componentRadiusTop` is one.  The
joint strict radius tail above any level `L ≥ 1` is therefore empty on that
sector.  Intersecting with the geometry does not change the previously proved
finite or cluster sign probabilities.

All finiteness and radius conclusions are restricted to the marked centres on
this explicit flat sector.  They are not global component finiteness, a radius
tail for arbitrary components, or a positive lower bound for the flat sector
in infinite volume.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FlatStar

open InfiniteVolume EnvironmentCompact ComponentBandBridge

noncomputable section

open Classical

set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The simultaneous exact geometry of all marked components: each is the
singleton at its seed and has the native top-valued radius equal to one. -/
def FlatFamilyGeometryAt (h : Lattice → ℤ) (seeds : ι → Lattice) : Prop :=
  ∀ i, complementComponent h (seeds i) = {seeds i} ∧
    componentRadiusTop h (seeds i) = 1

/-- Full-plane event carrying the exact simultaneous marked-component
geometry. -/
def FlatFamilyGeometryEvent (seeds : ι → Lattice) : Set Environment :=
  {ω | FlatFamilyGeometryAt (normalizedHeight ω) seeds}

/-- The joint strict radius tail of the marked family. -/
def FlatFamilyRadiusTailEvent (seeds : ι → Lattice) (L : ℝ) : Set Environment :=
  {ω | ∃ i, ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) (seeds i)}

/-- A flat star gives the literal singleton complementary component. -/
theorem flatFamily_complementComponent_eq_singleton
    {h : Lattice → ℤ} {seeds : ι → Lattice} (hf : FlatFamilyAt h seeds) (i : ι) :
    complementComponent h (seeds i) = {seeds i} :=
  complementComponent_eq_singleton_of_flatStar (hf i)

/-- Every component marked by a flat family is finite, simultaneously and
pointwise on the flat event. -/
theorem finiteComponentAt_of_flatFamilyEvent {seeds : ι → Lattice}
    {ω : Environment} (hω : ω ∈ FlatFamilyEvent seeds) (i : ι) :
    FiniteComponentAt (seeds i) ω := by
  exact flatStar_finiteComponent (hω i)

/-- At odd seeds, a flat family has exact native radius one at every marked
component.  The radius proof uses the literal dual fill, not a finite-support
or positive-support surrogate. -/
theorem flatFamily_componentRadiusTop_eq_one {h : Lattice → ℤ}
    {seeds : ι → Lattice} (hodd : ∀ i, OddFace (seeds i))
    (hf : FlatFamilyAt h seeds) (i : ι) :
    componentRadiusTop h (seeds i) = 1 := by
  have hcomp := flatFamily_complementComponent_eq_singleton hf i
  have hC := flatStar_finiteComponent (hf i)
  rw [componentRadiusTop_of_finite hC,
    SingletonComponent.dualRadius_singleton (hodd i) hcomp hC]
  simp

/-- The full exact marked geometry follows from the five-face certificates. -/
theorem flatFamily_geometryAt {h : Lattice → ℤ} {seeds : ι → Lattice}
    (hodd : ∀ i, OddFace (seeds i)) (hf : FlatFamilyAt h seeds) :
    FlatFamilyGeometryAt h seeds := by
  intro i
  exact ⟨flatFamily_complementComponent_eq_singleton hf i,
    flatFamily_componentRadiusTop_eq_one hodd hf i⟩

/-- Membership in the flat event forces membership in the exact simultaneous
geometry event. -/
theorem flatFamily_mem_geometryEvent {seeds : ι → Lattice}
    (hodd : ∀ i, OddFace (seeds i)) {ω : Environment}
    (hω : ω ∈ FlatFamilyEvent seeds) : ω ∈ FlatFamilyGeometryEvent seeds :=
  flatFamily_geometryAt hodd hω

/-- Intersecting an arbitrary signed flat fibre with its exact geometry is an
event-for-event no-op at odd seeds. -/
theorem flatFamilySigned_inter_geometryEvent {seeds : ι → Lattice}
    (hodd : ∀ i, OddFace (seeds i)) (s : ι → Bool) :
    FlatFamilySignedEvent seeds s ∩ FlatFamilyGeometryEvent seeds =
      FlatFamilySignedEvent seeds s := by
  apply Set.inter_eq_left.mpr
  intro ω hω
  exact flatFamily_mem_geometryEvent hodd hω.1

/-- The finite-torus version retains the residue certificate while imposing
all singleton and radius-one clauses. -/
theorem finiteFlatFamilySigned_inter_geometryEvent (n : ℕ)
    {seeds : ι → Lattice} (hodd : ∀ i, OddFace (seeds i)) (s : ι → Bool) :
    FiniteFlatFamilySignedEvent n seeds s ∩ FlatFamilyGeometryEvent seeds =
      FiniteFlatFamilySignedEvent n seeds s := by
  apply Set.inter_eq_left.mpr
  intro ω hω
  exact flatFamily_mem_geometryEvent hodd hω.1.1

/-- No marked radius exceeds a level `L ≥ 1` anywhere on the flat event. -/
theorem not_mem_flatFamilyRadiusTailEvent_of_flatFamily {seeds : ι → Lattice}
    (hodd : ∀ i, OddFace (seeds i)) {L : ℝ} (hL : 1 ≤ L)
    {ω : Environment} (hω : ω ∈ FlatFamilyEvent seeds) :
    ω ∉ FlatFamilyRadiusTailEvent seeds L := by
  rintro ⟨i, hi⟩
  rw [(flatFamily_geometryAt hodd hω i).2] at hi
  have hle : 1 ≤ ENNReal.ofReal L := by
    calc
      1 = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hL
  exact (not_lt_of_ge hle) hi

/-- A complete physical sign vector and a strict marked radius tail above one
cannot occur together. -/
theorem flatFamilySigned_inter_radiusTailEvent_eq_empty {seeds : ι → Lattice}
    (hodd : ∀ i, OddFace (seeds i)) {L : ℝ} (hL : 1 ≤ L) (s : ι → Bool) :
    FlatFamilySignedEvent seeds s ∩ FlatFamilyRadiusTailEvent seeds L = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ω hω
  exact not_mem_flatFamilyRadiusTailEvent_of_flatFamily hodd hL hω.1.1 hω.2

/-- The same exclusion persists after arbitrary intersection with a remote
observable `C`; no locality of `C` is needed for this geometric statement. -/
theorem flatFamilySigned_inter_remote_inter_radiusTailEvent_eq_empty
    (C : Set Environment) {seeds : ι → Lattice}
    (hodd : ∀ i, OddFace (seeds i)) {L : ℝ} (hL : 1 ≤ L) (s : ι → Bool) :
    (FlatFamilySignedEvent seeds s ∩ C) ∩ FlatFamilyRadiusTailEvent seeds L = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ω hω
  exact not_mem_flatFamilyRadiusTailEvent_of_flatFamily hodd hL hω.1.1.1 hω.2

/-- Exact vanishing of the joint marked radius tail on every physical sign
fibre, for an arbitrary ambient measure. -/
theorem measureReal_flatFamilySigned_inter_radiusTailEvent_eq_zero
    (μ : Measure Environment) {seeds : ι → Lattice}
    (hodd : ∀ i, OddFace (seeds i)) {L : ℝ} (hL : 1 ≤ L) (s : ι → Bool) :
    μ.real (FlatFamilySignedEvent seeds s ∩ FlatFamilyRadiusTailEvent seeds L) = 0 := by
  rw [flatFamilySigned_inter_radiusTailEvent_eq_empty hodd hL s]
  simp

/-- The remote-intersected marked radius tail has exactly zero real measure on
every sign fibre and every ambient measure. -/
theorem measureReal_flatFamilySignedRemote_inter_radiusTailEvent_eq_zero
    (μ : Measure Environment) (C : Set Environment) {seeds : ι → Lattice}
    (hodd : ∀ i, OddFace (seeds i)) {L : ℝ} (hL : 1 ≤ L) (s : ι → Bool) :
    μ.real ((FlatFamilySignedEvent seeds s ∩ C) ∩
      FlatFamilyRadiusTailEvent seeds L) = 0 := by
  rw [flatFamilySigned_inter_remote_inter_radiusTailEvent_eq_empty C hodd hL s]
  simp

/-- **Signed simultaneous-geometry law at a zero-winding weak cluster.**  The
complete sign probability and exact singleton/radius-one statistics hold on
one event, with the same `2 ^ (-|ι|)` factor as the unsigned flat sector. -/
theorem measureReal_flatFamilySigned_inter_geometry_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    {seeds : ι → Lattice} (hodd : ∀ i, OddFace (seeds i))
    (hinj : Function.Injective seeds) (s : ι → Bool) :
    (π : Measure Environment).real
        (FlatFamilySignedEvent seeds s ∩ FlatFamilyGeometryEvent seeds) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ *
        (π : Measure Environment).real (FlatFamilyEvent seeds) := by
  rw [flatFamilySigned_inter_geometryEvent hodd]
  exact measureReal_flatFamilySigned_eq_of_zeroWinding_cluster hφ hlim seeds hinj s

/-- The remote version of the signed simultaneous-geometry law at the same
actual zero-winding weak cluster. -/
theorem measureReal_flatFamilySignedRemote_inter_geometry_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (J : Finset Lattice) {C : Set Environment} (hC : IsClopen C)
    (hlocal : ∀ ω η, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    {seeds : ι → Lattice} (hodd : ∀ i, OddFace (seeds i))
    (hinj : Function.Injective seeds) (havoid : ∀ i, seeds i ∉ J)
    (s : ι → Bool) :
    (π : Measure Environment).real
        ((FlatFamilySignedEvent seeds s ∩ C) ∩ FlatFamilyGeometryEvent seeds) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ *
        (π : Measure Environment).real (FlatFamilyEvent seeds ∩ C) := by
  have heq : (FlatFamilySignedEvent seeds s ∩ C) ∩ FlatFamilyGeometryEvent seeds =
      FlatFamilySignedEvent seeds s ∩ C := by
    apply Set.inter_eq_left.mpr
    intro ω hω
    exact flatFamily_mem_geometryEvent hodd hω.1.1
  rw [heq]
  exact measureReal_flatFamilySigned_inter_remote_of_zeroWinding_cluster
    hφ hlim J hC hlocal seeds hinj havoid s

/-- The finite zero-winding law has the same exact signed geometry identity,
including its torus-residue certificate. -/
theorem measureReal_zeroWinding_finiteFlatFamilySigned_inter_geometry
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    {seeds : ι → Lattice} (hodd : ∀ i, OddFace (seeds i)) (s : ι → Bool) :
    (zeroWindingFiniteVolumeMeasure n).real
        (FiniteFlatFamilySignedEvent n seeds s ∩ FlatFamilyGeometryEvent seeds) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ *
        (zeroWindingFiniteVolumeMeasure n).real (FiniteFlatFamilyEvent n seeds) := by
  rw [finiteFlatFamilySigned_inter_geometryEvent n hodd]
  exact measureReal_zeroWinding_finiteFlatFamilySigned_eq n seeds s

/-- One atom has positive mass in a finite uniform pushforward.  This local
helper is used only for genuine finite-volume positivity. -/
private lemma measureReal_map_uniform_pos_of_mem_flatFamily
    {α β : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    {A : Set β} (hA : MeasurableSet A) {a : α} (ha : f a ∈ A) :
    0 < (Measure.map f (PMF.uniformOfFintype α).toMeasure).real A := by
  rw [map_measureReal_apply hf hA]
  let _ : Fintype (f ⁻¹' A) := Fintype.ofFinite _
  rw [Measure.real_def, PMF.toMeasure_uniformOfFintype_apply _ (hA.preimage hf)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  have ha' : a ∈ f ⁻¹' A := ha
  have hnum : 0 < Fintype.card (f ⁻¹' A) :=
    Fintype.card_pos_iff.mpr ⟨⟨a, ha'⟩⟩
  have hden : 0 < Fintype.card α := Fintype.card_pos
  exact div_pos (by exact_mod_cast hnum) (by exact_mod_cast hden)

/-- Every prescribed physical sign state, carrying all exact singleton and
radius-one clauses, has strictly positive mass in every even finite
zero-winding torus law with the stated odd/separation certificate.  This is a
finite-volume assertion only; it gives no positive lower bound in the limit. -/
theorem measureReal_zeroWinding_finiteFlatFamilySigned_inter_geometry_pos
    (m : ℕ) [NeZero (2 * m)] [Nonempty (ZeroWindingEnvironment (2 * m))]
    (seeds : ι → Lattice) (hodd : ∀ i, OddFace (seeds i))
    (hsep : Pairwise (fun i j => vertexMod (2 * m) (seeds i) ≠
      vertexMod (2 * m) (seeds j))) (s : ι → Bool) :
    0 < (zeroWindingFiniteVolumeMeasure (2 * m)).real
      (FiniteFlatFamilySignedEvent (2 * m) seeds s ∩ FlatFamilyGeometryEvent seeds) := by
  rw [finiteFlatFamilySigned_inter_geometryEvent (2 * m) hodd]
  let _ : Nonempty (FlatFamilyEnvironment (2 * m) seeds) :=
    nonempty_flatFamilyEnvironment_flatOdd m seeds hodd hsep
  obtain ⟨ω, hω⟩ := exists_flatFamily_sign (2 * m) seeds s
  unfold zeroWindingFiniteVolumeMeasure zeroWindingMeasure
  apply measureReal_map_uniform_pos_of_mem_flatFamily
    (measurable_zeroWindingLift (2 * m))
    (isClopen_finiteFlatFamilySignedEvent (2 * m) seeds s).1.measurableSet
  exact (periodicLift_mem_finiteFlatFamilySignedEvent_iff
    (2 * m) seeds s ω.1).mpr ⟨ω.2, hω⟩

end

end SquareIce.TorusLimit.FlatStar
