import SquareIce.RaySpinka.Coupling.NestedPosterior
import SquareIce.RaySpinka.Exploration.NestedSearch

set_option warningAsError true

/-!
# Conditional coupling on the two selected domains

In Step 3 of Ray–Spinka, §4.2, we condition separately on the two signed
exteriors. On equal domains we sample one uniform height. On distinct
domains we restart the coupling after subtracting the two boundary levels.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.NestedRestart

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding SignedExteriorSplice SearchExteriorPosterior
open MaximalEvenDomain (bd bd_subset)
open MaximalDomainSelectionFibre NestedSearch NestedPosterior

variable {D E G H : Finset Lattice} {a root : Lattice}

def Coupled {A B : Type} (μ : PMF A) (ν : PMF B) (R : A → B → Prop) : Prop :=
  ∃ q : PMF (A × B), q.map Prod.fst = μ ∧ q.map Prod.snd = ν ∧
    ∀ z ∈ q.support, R z.1 z.2

theorem independent {A B : Type} (μ : PMF A) (ν : PMF B)
    (R : A → B → Prop) (h : ∀ x ∈ μ.support, ∀ y ∈ ν.support, R x y) :
    Coupled μ ν R := by
  refine ⟨μ.bind (fun x => ν.map (fun y => (x, y))), ?_, ?_, ?_⟩
  · rw [PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_pure μ)
    apply congrArg (PMF.bind μ)
    funext x
    rw [PMF.map_comp]
    exact PMF.map_const ν x
  · rw [PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_const μ ν)
    apply congrArg (PMF.bind μ)
    funext x
    rw [PMF.map_comp]
    exact PMF.map_id ν
  · intro z hz
    obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact h x hx y hy

/-- We average over both exterior observations. -/
theorem mix {A B X Y : Type} (μ : PMF X) (ν : PMF Y)
    (L : X → PMF A) (R : Y → PMF B) (P : A → B → Prop)
    (h : ∀ x y, Coupled (L x) (R y) P) : Coupled (μ.bind L) (ν.bind R) P := by
  classical
  unfold Coupled at h
  choose q hl hr hs using h
  refine ⟨μ.bind (fun x => ν.bind (q x)), ?_, ?_, ?_⟩
  · simp only [PMF.map_bind, hl, PMF.bind_const]
  · simp only [PMF.map_bind, hr, PMF.bind_const]
  · intro z hz
    obtain ⟨x, _, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, _, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact hs x y z hz

/-- The induction hypothesis is needed only for a strict inclusion. -/
def Smaller (root a : Lattice) (E : Finset Lattice) : Prop :=
  ∀ (G H : Finset Lattice) [Fintype (Height01 G)] [Nonempty (Height01 G)]
    [Fintype (Height01 H)] [Nonempty (Height01 H)],
    G ⊆ E → H ⊂ G → EvenBoundary G → EvenBoundary H →
    ∀ (hH : FiniteSimplyConnected H) (haH : a ∉ H),
      Coupled (PMF.uniformOfFintype (Height01 H)) (PMF.uniformOfFintype (Height01 G))
        (Run root a hH haH)

private theorem interiors [i : Fintype (Height01 G)] [Nonempty (Height01 G)]
    [j : Fintype (Height01 H)] [Nonempty (Height01 H)]
    (ih : Smaller root a E) (hGE : G ⊆ E) (hHG : H ⊆ G)
    (heG : EvenBoundary G) (heH : EvenBoundary H)
    (hH : FiniteSimplyConnected H) (haH : a ∉ H) :
    Coupled (PMF.uniformOfFintype (Height01 H)) (PMF.uniformOfFintype (Height01 G))
      (fun u w => (H = G ∧ HEq u w) ∨ (H ⊂ G ∧ Run root a hH haH u w)) := by
  by_cases e : H = G
  · subst H
    cases Subsingleton.elim i j
    let μ := PMF.uniformOfFintype (Height01 G)
    refine ⟨μ.map (fun u => (u, u)), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]
      exact PMF.map_id μ
    · rw [PMF.map_comp]
      exact PMF.map_id μ
    · intro z hz
      obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact Or.inl ⟨rfl, HEq.rfl⟩
  · have strict : H ⊂ G := ⟨hHG, fun h => e (Finset.Subset.antisymm hHG h)⟩
    obtain ⟨q, hl, hr, hs⟩ := ih G H hGE strict heG heH hH haH
    exact ⟨q, hl, hr, fun z hz => Or.inr ⟨strict, hs z hz⟩⟩

/-- We preserve the two signed exterior laws, including the event that the
second search finds no domain. -/
theorem restart (ih : Smaller root a E) (hED : E ⊆ D)
    (hE : FiniteSimplyConnected E) (ha : a ∉ E)
    (hG : FiniteSimplyConnected G) (haG : a ∉ G) (hGE : G ⊆ E)
    (S : Set D) (b c : D → ℤ)
    [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    [Fintype (ObservedHeight S c)] [Nonempty (ObservedHeight S c)]
    (hS : ∀ v ∈ S, Retained (E := G) v)
    (ord : ∀ x : ObservedHeight S b, ∀ y : ObservedHeight S c,
      ∀ v : D, v.1 ∈ bd G → |x.1.1 v| ≤ |y.1.1 v|)
    (x : ObservedHeight S b) (y : ObservedHeight S c)
    (hy : search root hE ha y.1 = some G) :
    Coupled (residual root hG haG S b x) (residual root hE ha S c y)
      (Run root a hE ha) := by
  classical
  let L := residual root hG haG S b x
  let R := residual root hE ha S c y
  have keep (f : Height01 D) (hf : f ∈ L.support) (g : Height01 D) (hg : g ∈ R.support) :
      search root hE ha g = some G ∧ Ordered G f g ∧
      search root hG haG f = search root hG haG x.1 := by
    refine ⟨(support_selection root hE ha S c y hg).trans hy, ?_,
      support_selection root hG haG S b x hf⟩
    intro v hv
    have hd := hED (hGE (bd_subset G hv))
    rw [extendHeight, dif_pos hd, extendHeight, dif_pos hd]
    exact ord ⟨f, support_observed root hG haG S b x hf⟩
      ⟨g, support_observed root hE ha S c y hg⟩ ⟨v, hd⟩ hv
  cases hx : search root hG haG x.1 with
  | none =>
    apply independent
    intro f hf g hg
    obtain ⟨hy', ho, hx'⟩ := keep f hf g hg
    exact .noInner hy' ho (hx'.trans hx)
  | some H =>
    have adm := (largestActual_some hG haG hx).1
    have haH : a ∉ H := fun h => haG (adm.1 h)
    let _ := height01Fintype G a haG
    let _ := height_nonempty G
    let _ := height01Fintype H a haH
    let _ := height_nonempty H
    obtain ⟨hHD, heH, l, hl, hL⟩ := selected root hG haG (hGE.trans hED) S b hS x hx
    obtain ⟨hGD, heG, k, hk, hR⟩ := selected_of_retained root hE ha hED S c hS y hy
    obtain ⟨q, ql, qr, qs⟩ := interiors ih hGE adm.1 heG heH adm.2.2.1 haH
    let left (u : Height01 H) := (splice hHD heH x.1 (6*l) hl u).1
    let right (w : Height01 G) := (splice hGD heG y.1 (6*k) hk w).1
    let p := q.map (fun z => (left z.1, right z.2))
    have pl : p.map Prod.fst = L := by
      unfold p
      rw [PMF.map_comp]
      change q.map (left ∘ Prod.fst) = _
      rw [← PMF.map_comp, ql]
      exact hL.symm
    have pr : p.map Prod.snd = R := by
      unfold p
      rw [PMF.map_comp]
      change q.map (right ∘ Prod.snd) = _
      rw [← PMF.map_comp, qr]
      exact hR.symm
    refine ⟨p, pl, pr, ?_⟩
    intro z hz
    have hf : z.1 ∈ L.support := by
      rw [← pl, PMF.mem_support_map_iff]
      exact ⟨z, hz, rfl⟩
    have hg : z.2 ∈ R.support := by
      rw [← pr, PMF.mem_support_map_iff]
      exact ⟨z, hz, rfl⟩
    obtain ⟨hy', ho, hx'⟩ := keep z.1 hf z.2 hg
    obtain ⟨⟨u,w⟩, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have sl := shift_splice hHD heH x.1 l hl u
    have sr := shift_splice hGD heG y.1 k hk w
    rcases qs (u,w) hw with ⟨e, eq⟩ | ⟨lt, step⟩
    · subst H
      have eu : u = w := eq_of_heq eq
      subst w
      exact .common hy' ho (hx'.trans hx) u sl sr
    · exact .restart hy' ho (hx'.trans hx) lt sl sr step

end SquareIce.RaySpinka.NestedRestart
