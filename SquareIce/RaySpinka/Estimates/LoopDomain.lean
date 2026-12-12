import SquareIce.RaySpinka.Estimates.AnnulusComparison
import SquareIce.RaySpinka.Geometry.SimpleDiagonalGeometry

set_option autoImplicit false
set_option warningAsError true

/-!
# Admissible domains inside certified level loops

We take the component of the origin and fill its bounded complementary
components. The exterior paths in the certificate keep the resulting
domain inside the original enclosure. This construction preserves nesting.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain Coupling

variable {D I J : Finset Lattice} {h : Lattice → ℤ} {r : ℕ}

private theorem reach_subset {S T : Set Lattice} {x y : Lattice}
    (hst : S ⊆ T) (p : Reach S x y) : Reach T x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨e.1, hst e.2.1, hst e.2.2⟩

/-- Taking the component of the origin and filling it preserves inclusion
when the ambient domain and the exterior point are fixed. -/
theorem loop_domain_mono {a : Lattice} (hIJ : I ⊆ J) :
    fill D (rootComponent I 0) a ⊆ fill D (rootComponent J 0) a := by
  classical
  have hr : rootComponent I 0 ⊆ rootComponent J 0 := by
    intro x hx
    obtain ⟨hi, p⟩ := mem_rootComponent.mp hx
    exact mem_rootComponent.mpr ⟨hIJ hi, reach_subset hIJ p⟩
  intro x hx
  obtain ⟨hd, hn⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hd, fun h => hn ⟨fun hi => h.1 (hr hi), ?_⟩⟩
  exact reach_subset (S := (rootComponent J 0 : Set Lattice)ᶜ) (fun _ hv hi => hv (hr hi)) h.2

private theorem exterior_path (γ : CertifiedLevelLoop h 0 2) {x : Lattice}
    (hx : x ∉ γ.enclosed) :
    Reach ((γ.enclosed : Set Lattice)ᶜ) x γ.exterior := by
  have p : Relation.ReflTransGen (AvoidingColoringStep γ.circuit) x γ.exterior :=
    by_contra fun hn => hx ((γ.separates x).mpr (Or.inr hn))
  suffices ∀ y, Relation.ReflTransGen (AvoidingColoringStep γ.circuit) x y →
      y ∉ γ.enclosed ∧ Reach ((γ.enclosed : Set Lattice)ᶜ) x y from (this _ p).2
  intro y hp
  induction hp with
  | refl => exact ⟨hx, .refl⟩
  | tail _ e ih =>
    have hy := fun h => e.2.2 (mem_circuit_of_adjacent_not_mem (γ := γ)
      h ih.1 (coloringAdjacent_symm e.1))
    exact ⟨hy, ih.2.tail ⟨e.1, ih.1, hy⟩⟩

private theorem fill_subset_enclosed {a : Lattice} (γ : CertifiedLevelLoop h 0 2) (ha : a ∉ γ.enclosed) :
    fill D (rootComponent γ.enclosed 0) a ⊆ γ.enclosed := by
  classical
  intro x hx
  by_contra hx'
  have rev {v w : Lattice} {S : Set Lattice} (p : Reach S v w) : Reach S w v := by
    induction p with
    | refl => exact .refl
    | tail _ e ih =>
      exact .head ⟨coloringAdjacent_symm e.1, e.2.2, e.2.1⟩ ih
  have p := (exterior_path γ hx').trans (rev (exterior_path γ ha))
  apply (Finset.mem_filter.mp hx).2
  exact ⟨fun hu => hx' (mem_rootComponent.mp hu).1,
    reach_subset (S := (γ.enclosed : Set Lattice)ᶜ)
      (fun _ hz hu => hz (mem_rootComponent.mp hu).1) p⟩

private theorem box_subset_root (hin : vertexBox 0 r ⊆ I) :
    vertexBox 0 r ⊆ rootComponent I 0 := by
  let d := fun z : Lattice => z.1.natAbs + z.2.natAbs
  intro z hz
  induction z using WellFounded.induction (measure d).wf with
  | h z ih =>
    by_cases h0 : z = 0
    · subst z
      exact mem_rootComponent.mpr ⟨hin hz, .refl⟩
    have hp : ∃ v ∈ vertexBox 0 r, ColoringAdjacent v z ∧ d v < d z := by
      obtain ⟨x, y⟩ := z
      simp only [d, vertexBox, Finset.mem_product, Finset.mem_Icc,
        Prod.fst_zero, Prod.snd_zero] at hz ⊢
      rcases lt_trichotomy x 0 with hx | hx | hx
      · exact ⟨(x + 1, y), by omega, Or.inr (Or.inl rfl), by dsimp; omega⟩
      · have hy : y ≠ 0 := fun h => h0 (Prod.ext hx h)
        rcases hy.lt_or_gt with hy | hy
        · exact ⟨(x, y + 1), by omega, Or.inr (Or.inr (Or.inr rfl)), by dsimp; omega⟩
        · exact ⟨(x, y - 1), by omega, Or.inr (Or.inr (Or.inl (by simp [north]))), by dsimp; omega⟩
      · exact ⟨(x - 1, y), by omega, Or.inl (by simp [east]), by dsimp; omega⟩
    obtain ⟨v, hv, e, hd⟩ := hp
    have p := (mem_rootComponent.mp (ih v hd hv)).2
    exact mem_rootComponent.mpr ⟨hin hz, p.tail ⟨e, hin hv, hin hz⟩⟩

/-- A certified even level loop enclosing a box determines an admissible
domain of the same level, still enclosing that box. -/
theorem loop_domain (hD : FiniteSimplyConnected D) {a : Lattice} (ha : a ∉ D)
    (γ : EssentialLoopDatum h 0)
    (hcap : γ.certificate.enclosed ⊆ D) (hin : vertexBox 0 r ⊆ γ.certificate.enclosed)
    (he : ∀ v ∈ γ.certificate.circuit, EvenVertex v) :
    let F := fill D (rootComponent γ.certificate.enclosed 0) a
    Admissible γ.certificate.enclosed 0 (fun v => h v = γ.height) F ∧ vertexBox 0 r ⊆ F := by
  have hu : rootComponent γ.certificate.enclosed 0 ⊆ D :=
    fun _ hv => hcap (mem_rootComponent.mp hv).1
  have hb := (box_subset_root hin).trans (subset_fill hu a)
  refine ⟨⟨fill_subset_enclosed γ.certificate (fun h => ha (hcap h)),
    hb (center_mem_vertexBox _ _), simplyConnected_fill hu hD
      (rootComponent_connected γ.certificate.target_mem) ha, ?_⟩, hb⟩
  intro v hv
  have hc := bd_enclosed_subset_circuit γ.certificate
    (bd_rootComponent_subset (bd_fill_subset hu hD.complement ha hv))
  exact ⟨he v hc, γ.exact_level v hc⟩

open SimpleDiagonalGeometry
variable {q u n : ℕ}

/-- We retain the separating circuit and its enclosure and forget its level. -/
def loopGeometry (γ : EssentialLoopDatum h 0) : LoopGeometry 0 :=
  { γ.certificate with level := fun _ _ => rfl }

/-- A sequence of $n$ nested simple even diagonal level loops enclosing
the inner box, with consecutive heights differing by two. For the lower
bound (4.2) in Ray–Spinka we only need the existence of such a sequence. -/
def NestedLoops (q u n : ℕ) (x : Height01 D) : Prop :=
  ∃ l : List (EssentialLoopDatum (extendHeight D x) 0),
    l.length = n ∧ l.IsChain EssentialLoopStep ∧
    ∀ γ ∈ l, SimpleDiagonalLoop (loopGeometry γ) ∧
      γ.certificate.enclosed ⊆ vertexBox 0 (2 ^ (q + u)) ∧
      vertexBox 0 (2 ^ q) ⊆ γ.certificate.enclosed

/-- We fill the component containing the origin for each loop in the list.
The resulting domains are nested and retain their boundary levels. -/
theorem nestedBoundaries_of_loops {x : Height01 D} (hD : FiniteSimplyConnected D)
    (hbox : vertexBox 0 (2 ^ (q + u)) ⊆ D) (h : NestedLoops q u n x) :
    NestedBoundaries q u n x := by
  obtain ⟨l, rfl, hc, hg⟩ := h
  obtain ⟨a, ha⟩ := hD.complement.1
  let T := EssentialLoopDatum (extendHeight D x) 0
  let F := fun γ : T => fill D (rootComponent γ.certificate.enclosed 0) a
  have hd (γ : T) (hγ : γ ∈ l) :
      Admissible γ.certificate.enclosed 0 (fun v => extendHeight D x v = γ.height) (F γ) ∧
      vertexBox 0 (2 ^ q) ⊆ F γ := by
    obtain ⟨hs, ho, hi⟩ := hg γ hγ
    exact loop_domain hD ha γ (ho.trans hbox) hi (List.forall_iff_forall_mem.mp hs.even)
  have ht (γ : T) (t : List T) (hs : (γ :: t).IsChain EssentialLoopStep)
      (hm : ∀ δ ∈ γ :: t, δ ∈ l) : Further q x t.length (F γ) γ.height := by
    induction t generalizing γ with
    | nil => exact (hd γ (hm _ (by simp))).2
    | cons δ t ih =>
      obtain ⟨⟨hj, hn⟩, hs'⟩ := List.isChain_cons_cons.mp hs
      have hm' : ∀ η ∈ δ :: t, η ∈ l := fun η hη => hm η (List.mem_cons_of_mem _ hη)
      exact ⟨F δ, δ.height, hj, ⟨loop_domain_mono hn, (hd δ (hm' _ (by simp))).1.2⟩,
        ih δ hs' hm'⟩
  cases l with
  | nil => exact trivial
  | cons γ t =>
    have hγ := (hd γ (by simp)).1
    exact ⟨F γ, γ.height, Int.even_iff.mpr γ.height_even,
      ⟨hγ.1.trans (hg γ (by simp)).2.1, hγ.2⟩, ht γ t hc (fun _ hz => hz)⟩

end SquareIce.RaySpinka.SelectedZero
