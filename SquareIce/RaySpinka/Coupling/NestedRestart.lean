import SquareIce.RaySpinka.Coupling.NestedPosterior
import SquareIce.RaySpinka.Coupling.RestartLaw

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
open MaximalDomainSelectionFibre NestedSearch NestedPosterior NestedHistory

variable {D E G H : Finset Lattice} {a root : Lattice}

/-- The support describes each run. The law of the subsequent path also
records how we sample at every strict restart. -/
def Coupled {F : Finset Lattice} (root : Lattice) (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (μ : PMF (Height01 E)) (ν : PMF (Height01 D)) : Prop :=
  ∃ q : PMF (Height01 E × Height01 D), q.map Prod.fst = μ ∧ q.map Prod.snd = ν ∧
    (∀ z ∈ q.support, Run root a hF ha z.1 z.2) ∧
    RestartLaw root a F (q.map (tail ∘ path root hF ha))

theorem independent {F : Finset Lattice} {hF : FiniteSimplyConnected F} {ha : a ∉ F}
    {μ : PMF (Height01 E)} {ν : PMF (Height01 D)}
    (h : ∀ x ∈ μ.support, ∀ y ∈ ν.support, Run root a hF ha x y ∧
      tail (path root hF ha (x,y)) = fun _ => .failed) :
    Coupled root hF ha μ ν := by
  let p := μ.bind (fun x => ν.map (fun y => (x, y)))
  have hp (z) (hz : z ∈ p.support) : Run root a hF ha z.1 z.2 ∧
      tail (path root hF ha z) = fun _ => .failed := by
    obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact h x hx y hy
  refine ⟨p, ?_, ?_, fun z hz => (hp z hz).1,
    .constant (fun z hz => (hp z hz).2) .failed⟩
  all_goals unfold p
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

/-- We average over both exterior observations. -/
theorem mix {X Y : Type} (μ : PMF X) (ν : PMF Y)
    (L : X → PMF (Height01 E)) (R : Y → PMF (Height01 D))
    {F : Finset Lattice} {hF : FiniteSimplyConnected F} {ha : a ∉ F}
    (h : ∀ x y, Coupled root hF ha (L x) (R y)) :
    Coupled root hF ha (μ.bind L) (ν.bind R) := by
  classical
  unfold Coupled at h
  choose q hl hr hs ht using h
  refine ⟨μ.bind (fun x => ν.bind (q x)), ?_, ?_, ?_, ?_⟩
  · simp only [PMF.map_bind, hl, PMF.bind_const]
  · simp only [PMF.map_bind, hr, PMF.bind_const]
  · intro z hz
    obtain ⟨x, _, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, _, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact hs x y z hz
  · exact .average μ _ (fun x _ => .average ν (q x) fun y _ => ht x y)

/-- The induction hypothesis is needed only for a strict inclusion. -/
def Smaller (root a : Lattice) (E : Finset Lattice) : Prop :=
  ∀ (G H : Finset Lattice) [Fintype (Height01 G)] [Nonempty (Height01 G)]
    [Fintype (Height01 H)] [Nonempty (Height01 H)],
    G ⊆ E → H ⊂ G → EvenBoundary G → EvenBoundary H →
    ∀ (hH : FiniteSimplyConnected H) (haH : a ∉ H),
      Coupled root hH haH (PMF.uniformOfFintype (Height01 H)) (PMF.uniformOfFintype (Height01 G))

private theorem interiors [i : Fintype (Height01 G)] [Nonempty (Height01 G)]
    [j : Fintype (Height01 H)] [Nonempty (Height01 H)]
    (ih : Smaller root a E) (hGE : G ⊆ E) (hHG : H ⊆ G)
    (heG : EvenBoundary G) (heH : EvenBoundary H)
    (hH : FiniteSimplyConnected H) (haH : a ∉ H)
    (hG : FiniteSimplyConnected G) :
    ∃ q : PMF (Height01 H × Height01 G),
      q.map Prod.fst = PMF.uniformOfFintype (Height01 H) ∧
      q.map Prod.snd = PMF.uniformOfFintype (Height01 G) ∧
      (∀ z ∈ q.support, (H = G ∧ HEq z.1 z.2) ∨ (H ⊂ G ∧ Run root a hH haH z.1 z.2)) ∧
      (H ≠ G → RestartLaw root a E (q.map (path root hH haH))) := by
  by_cases e : H = G
  · subst H
    cases Subsingleton.elim i j
    let μ := PMF.uniformOfFintype (Height01 G)
    refine ⟨μ.map (fun u => (u, u)), ?_, ?_, ?_, fun h => (h rfl).elim⟩
    · rw [PMF.map_comp]
      exact PMF.map_id μ
    · rw [PMF.map_comp]
      exact PMF.map_id μ
    · intro z hz
      obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact Or.inl ⟨rfl, HEq.rfl⟩
  · have strict : H ⊂ G := ⟨hHG, fun h => e (Finset.Subset.antisymm hHG h)⟩
    obtain ⟨q, hl, hr, hs, ht⟩ := ih G H hGE strict heG heH hH haH
    exact ⟨q, hl, hr, fun z hz => Or.inr ⟨strict, hs z hz⟩,
      fun _ => .pair hHG hGE heH heG hG q hl hr hs ht⟩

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
    Coupled root hE ha (residual root hG haG S b x) (residual root hE ha S c y) := by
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
    exact ⟨.noInner hy' ho (hx'.trans hx), path_noInner hy' (hx'.trans hx)⟩
  | some H =>
    have adm := (largestActual_some hG haG hx).1
    have haH : a ∉ H := fun h => haG (adm.1 h)
    let _ := height01Fintype G a haG
    let _ := height_nonempty G
    let _ := height01Fintype H a haH
    let _ := height_nonempty H
    obtain ⟨hHD, heH, l, hl, hL⟩ := selected root hG haG (hGE.trans hED) S b hS x hx
    obtain ⟨hGD, heG, k, hk, hR⟩ := selected_of_retained root hE ha hED S c hS y hy
    obtain ⟨q, ql, qr, qs, qt⟩ := interiors ih hGE adm.1 heG heH adm.2.2.1 haH hG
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
    have selected_pair (z) (hz : z ∈ p.support) :
        search root hE ha z.2 = some G ∧ Ordered G z.1 z.2 ∧
        search root hG haG z.1 = some H := by
      have hf : z.1 ∈ L.support := by
        rw [← pl, PMF.mem_support_map_iff]
        exact ⟨z, hz, rfl⟩
      have hg : z.2 ∈ R.support := by
        rw [← pr, PMF.mem_support_map_iff]
        exact ⟨z, hz, rfl⟩
      obtain ⟨hy', ho, hx'⟩ := keep z.1 hf z.2 hg
      exact ⟨hy', ho, hx'.trans hx⟩
    refine ⟨p, pl, pr, ?_, ?_⟩
    · intro z hz
      obtain ⟨hy', ho, hx'⟩ := selected_pair z hz
      obtain ⟨⟨u,w⟩, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have sl := shift_splice hHD heH x.1 l hl u
      have sr := shift_splice hGD heG y.1 k hk w
      rcases qs (u,w) hw with ⟨e, eq⟩ | ⟨lt, step⟩
      · subst H
        have eu : u = w := eq_of_heq eq
        subst w
        exact .common hy' ho hx' u sl sr
      · exact .restart hy' ho hx' lt sl sr step
    · by_cases eq : H = G
      · subst H
        refine RestartLaw.constant (w := fun _ => (.common G : Stage a)) ?_ .common
        intro z hz
        obtain ⟨hy', _, hx'⟩ := selected_pair z hz
        exact path_common hy' hx'
      refine Eq.mp (congrArg (RestartLaw root a E) ?_) (qt eq)
      unfold p
      rw [PMF.map_comp]
      symm
      apply map_eq
      intro z hz
      have hp : (left z.1, right z.2) ∈ p.support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
      obtain ⟨hy', _, hx'⟩ := selected_pair _ hp
      exact (path_restart hy' hx' (Finset.ssubset_iff_subset_ne.mpr ⟨adm.1, eq⟩)
        adm.2.2.1 haH).trans (path_shift hHD (adm.1.trans hGD) (Finset.Subset.refl H) adm.1
          (shift_splice hHD heH x.1 l hl z.1) (shift_splice hGD heG y.1 k hk z.2))

end SquareIce.RaySpinka.NestedRestart
