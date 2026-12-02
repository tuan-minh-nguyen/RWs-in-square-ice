import SquareIce.TorusLimit.DiagonalUpperEnvelope

set_option warningAsError true

/-!
# Below-path stability of the greatest monotone signed trace

The pointwise greatest trace in `DiagonalUpperEnvelope` is stable under any
height change which agrees on and above that trace.  Indeed, if `q` is a trace
for the new height, the pointwise maximum of the old greatest trace and `q`
is a trace for the old height: whenever the maximum chooses a vertex of `q`,
that vertex lies on or above the old trace.  Maximality in the old height
therefore bounds every new trace by the old one.  The old trace also remains
present, so it is again the pointwise greatest trace.

This is below-path exterior stability for the full finite class of
progress-monotone traces.  It does not include backtracking paths, does not
construct a polar domain, and does not assert a probability estimate.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

open Components InfiniteVolume OrderedRectangleCrossings

namespace MonotoneSignedTrace

variable {h g : Lattice → ℤ} {x z : Lattice} {n : ℕ} {sign : ℤ}

/-- The exterior read by an on-or-above observation of a column-height
function.  Vertices outside the finitely many progress columns impose no
condition and hence belong to this exterior. -/
def upperExterior (z : Lattice) (y : Fin (n + 1) → ℤ) : Set Lattice :=
  {v | ∀ i : Fin (n + 1), v.1 = z.1 + (i : ℤ) → y i ≤ v.2}

private theorem evenSpin_congr_at {h g : Lattice → ℤ} {v : Lattice}
    (hv : h v = g v) : evenSpin h v = evenSpin g v := by
  unfold evenSpin
  rw [hv]

/-- The complementary region strictly below at least one column of the trace. -/
def strictlyBelow (z : Lattice) (y : Fin (n + 1) → ℤ) : Set Lattice :=
  {v | ∃ i : Fin (n + 1), v.1 = z.1 + (i : ℤ) ∧ v.2 < y i}

/-- On the progress columns, the upper exterior and the strictly-below region
are complementary. -/
theorem mem_upperExterior_iff_not_strictlyBelow (z : Lattice)
    (y : Fin (n + 1) → ℤ) (v : Lattice) :
    v ∈ upperExterior z y ↔ v ∉ strictlyBelow z y := by
  constructor
  · intro hv
    rintro ⟨i, hcol, hlt⟩
    exact (not_le_of_gt hlt) (hv i hcol)
  · intro hv j hcol
    apply le_of_not_gt
    intro hlt
    exact hv ⟨j, hcol, hlt⟩

/-- Equality of indices from equality of the first coordinates of two trace
columns. -/
private theorem fin_eq_of_column_eq {i j : Fin (n + 1)} {z : Lattice}
    (hij : z.1 + (i : ℤ) = z.1 + (j : ℤ)) : i = j := by
  apply Fin.ext
  have hij' : (i : ℤ) = (j : ℤ) := by omega
  exact_mod_cast hij'

/-- Every vertex of a trace belongs to its own upper exterior. -/
theorem vertex_mem_upperExterior (z : Lattice) (y : Fin (n + 1) → ℤ)
    (i : Fin (n + 1)) : vertex z y i ∈ upperExterior z y := by
  intro j hj
  have hji : j = i := fin_eq_of_column_eq hj.symm
  subst j
  exact le_rfl

/-- If a donor vertex is on or above another column-height function in its own
column, then it belongs to that function's upper exterior. -/
theorem donor_mem_upperExterior {p q : Fin (n + 1) → ℤ} (z : Lattice)
    (i : Fin (n + 1)) (hpq : p i ≤ q i) :
    vertex z q i ∈ upperExterior z p := by
  intro j hj
  have hji : j = i := fin_eq_of_column_eq hj.symm
  subst j
  exact hpq

/-- Transport a trace across a height change fixed on its upper exterior.
All endpoint, parity, step, and rectangle-support data are unchanged. -/
def transportOfEqOnUpper (p : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z p.y, h v = g v) :
    MonotoneSignedTrace g x z n sign where
  y := p.y
  head := p.head
  even := p.even
  step := p.step
  spin := by
    intro i
    exact (evenSpin_congr_at
      (heq _ (vertex_mem_upperExterior z p.y i))).symm.trans (p.spin i)
  start_progress := p.start_progress
  support := p.support

@[simp] theorem transportOfEqOnUpper_y (p : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z p.y, h v = g v) :
    (transportOfEqOnUpper p heq).y = p.y := rfl

@[simp] theorem transportOfEqOnUpper_toList
    (p : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z p.y, h v = g v) :
    (transportOfEqOnUpper p heq).toList = p.toList := rfl

/-- Pointwise maximum of traces over possibly different height functions.
Only the spin certificate depends on the first height function. -/
def upperAcross (p : MonotoneSignedTrace h x z n sign)
    (q : MonotoneSignedTrace g x z n sign)
    (hspin : ∀ i : Fin (n + 1),
      evenSpin h (vertex z (fun j => max (p.y j) (q.y j)) i) = sign) :
    MonotoneSignedTrace h x z n sign where
  y := fun i => max (p.y i) (q.y i)
  head := by rw [p.head, q.head, max_self]
  even := by
    intro i
    by_cases hpq : p.y i ≤ q.y i
    · rw [max_eq_right hpq]
      exact q.even i
    · rw [max_eq_left (le_of_not_ge hpq)]
      exact p.even i
  step := by
    intro i
    have hbound := abs_max_sub_max_le_max
      (p.y i.succ) (q.y i.succ) (p.y i.castSucc) (q.y i.castSucc)
    rw [p.step i, q.step i] at hbound
    norm_num at hbound
    have hne : max (p.y i.succ) (q.y i.succ) ≠
        max (p.y i.castSucc) (q.y i.castSucc) := by
      intro heq
      have hp0 := p.even i.castSucc
      have hq0 := q.even i.castSucc
      have hp1 := p.even i.succ
      have hq1 := q.even i.succ
      simp only [EvenFace, Fin.val_succ, Fin.val_castSucc] at hp0 hq0 hp1 hq1
      rcases hp0 with ⟨a, ha⟩
      rcases hq0 with ⟨b, hb⟩
      rcases hp1 with ⟨c, hc⟩
      rcases hq1 with ⟨d, hd⟩
      by_cases h0 : p.y i.castSucc ≤ q.y i.castSucc <;>
        by_cases h1 : p.y i.succ ≤ q.y i.succ
      · rw [max_eq_right h0, max_eq_right h1] at heq
        omega
      · rw [max_eq_right h0, max_eq_left (le_of_not_ge h1)] at heq
        omega
      · rw [max_eq_left (le_of_not_ge h0), max_eq_right h1] at heq
        omega
      · rw [max_eq_left (le_of_not_ge h0),
          max_eq_left (le_of_not_ge h1)] at heq
        omega
    have habs : |max (p.y i.succ) (q.y i.succ) -
        max (p.y i.castSucc) (q.y i.castSucc)| ≠ 0 :=
      abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hnonneg : 0 ≤ |max (p.y i.succ) (q.y i.succ) -
        max (p.y i.castSucc) (q.y i.castSucc)| := abs_nonneg _
    omega
  spin := hspin
  start_progress := p.start_progress
  support := by
    intro i
    by_cases hpq : p.y i ≤ q.y i
    · rw [max_eq_right hpq]
      exact q.support i
    · rw [max_eq_left (le_of_not_ge hpq)]
      exact p.support i

/-- On-or-above agreement supplies exactly the spin certificate needed by
`upperAcross`. -/
theorem spin_upperAcross_of_eqOnUpper (p : MonotoneSignedTrace h x z n sign)
    (q : MonotoneSignedTrace g x z n sign)
    (heq : ∀ v ∈ upperExterior z p.y, h v = g v) (i : Fin (n + 1)) :
    evenSpin h (vertex z (fun j => max (p.y j) (q.y j)) i) = sign := by
  by_cases hpq : p.y i ≤ q.y i
  · have hv : vertex z (fun j => max (p.y j) (q.y j)) i = vertex z q.y i := by
      dsimp only [vertex]
      rw [max_eq_right hpq]
    calc
      evenSpin h (vertex z (fun j => max (p.y j) (q.y j)) i) =
          evenSpin h (vertex z q.y i) := congrArg (evenSpin h) hv
      _ = evenSpin g (vertex z q.y i) :=
        evenSpin_congr_at (heq _ (donor_mem_upperExterior z i hpq))
      _ = sign := q.spin i
  · have hv : vertex z (fun j => max (p.y j) (q.y j)) i = vertex z p.y i := by
      dsimp only [vertex]
      rw [max_eq_left (le_of_not_ge hpq)]
    exact (congrArg (evenSpin h) hv).trans (p.spin i)

/-- The cross-height maximum is an old-height trace whenever the heights
agree on the first trace's upper exterior. -/
def upperAcrossOfEqOnUpper (p : MonotoneSignedTrace h x z n sign)
    (q : MonotoneSignedTrace g x z n sign)
    (heq : ∀ v ∈ upperExterior z p.y, h v = g v) :
    MonotoneSignedTrace h x z n sign :=
  upperAcross p q (spin_upperAcross_of_eqOnUpper p q heq)

@[simp] theorem upperAcrossOfEqOnUpper_y
    (p : MonotoneSignedTrace h x z n sign) (q : MonotoneSignedTrace g x z n sign)
    (heq : ∀ v ∈ upperExterior z p.y, h v = g v) :
    (upperAcrossOfEqOnUpper p q heq).y = fun i => max (p.y i) (q.y i) := rfl

/-- Any trace after a below-path height change is dominated by the old global
upper envelope. -/
theorem le_globalUpper_of_eqOnUpper (p0 : MonotoneSignedTrace h x z n sign)
    (q : MonotoneSignedTrace g x z n sign)
    (heq : ∀ v ∈ upperExterior z (globalUpper p0).y, h v = g v)
    (i : Fin (n + 1)) : q.y i ≤ (globalUpper p0).y i := by
  have hmax := le_globalUpper p0 (upperAcrossOfEqOnUpper (globalUpper p0) q heq) i
  exact (le_max_right _ _).trans hmax

/-- The old greatest trace, transported unchanged to the new height. -/
noncomputable def stableGlobalUpper (p0 : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z (globalUpper p0).y, h v = g v) :
    MonotoneSignedTrace g x z n sign :=
  transportOfEqOnUpper (globalUpper p0) heq

/-- The transported old envelope is a greatest trace for the new height. -/
theorem le_stableGlobalUpper (p0 : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z (globalUpper p0).y, h v = g v)
    (q : MonotoneSignedTrace g x z n sign) (i : Fin (n + 1)) :
    q.y i ≤ (stableGlobalUpper p0 heq).y i :=
  le_globalUpper_of_eqOnUpper p0 q heq i

/-- The geometric path of the stabilized envelope is literally unchanged. -/
@[simp] theorem stableGlobalUpper_toList (p0 : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z (globalUpper p0).y, h v = g v) :
    (stableGlobalUpper p0 heq).toList = (globalUpper p0).toList := rfl

/-- Any greatest trace for the new height equals the transported old one. -/
theorem eq_stableGlobalUpper_of_greatest (p0 : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z (globalUpper p0).y, h v = g v)
    (q : MonotoneSignedTrace g x z n sign)
    (hq : ∀ r : MonotoneSignedTrace g x z n sign, ∀ i, r.y i ≤ q.y i) :
    q = stableGlobalUpper p0 heq := by
  apply trace_ext
  funext i
  apply le_antisymm
  · exact le_stableGlobalUpper p0 heq q i
  · exact hq (stableGlobalUpper p0 heq) i

/-- The folded global maximum in the new height is the transported old
maximum, independently of the seed used for the fold. -/
theorem globalUpper_eq_stableGlobalUpper (p0 : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z (globalUpper p0).y, h v = g v)
    (q0 : MonotoneSignedTrace g x z n sign) :
    globalUpper q0 = stableGlobalUpper p0 heq := by
  apply eq_stableGlobalUpper_of_greatest p0 heq
  intro r i
  exact le_globalUpper q0 r i

/-- Exact list-path stability for every folded global maximum after a
below-path height change. -/
theorem globalUpper_toList_eq_of_eqOnUpper
    (p0 : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z (globalUpper p0).y, h v = g v)
    (q0 : MonotoneSignedTrace g x z n sign) :
    (globalUpper q0).toList = (globalUpper p0).toList := by
  rw [globalUpper_eq_stableGlobalUpper p0 heq q0, stableGlobalUpper_toList]

/-- The stabilized trace retains its actual self-avoiding crossing package. -/
theorem stableGlobalUpper_selfAvoiding (p0 : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z (globalUpper p0).y, h v = g v)
    (i : ℕ) (hi : crossingOrder 0 (z - x) + 24 * (n : ℤ) = (i : ℤ)) :
    SelfAvoidingPathCrossingAtStartIndex g x n 0 sign i
      (stableGlobalUpper p0 heq).toList :=
  toList_selfAvoidingPathCrossingAtStartIndex (stableGlobalUpper p0 heq) i hi

/-- Consequently the self-avoiding crossing of every new folded maximum is the
old geometric crossing, not merely an isomorphic path event. -/
theorem globalUpper_selfAvoiding_eq_of_eqOnUpper
    (p0 : MonotoneSignedTrace h x z n sign)
    (heq : ∀ v ∈ upperExterior z (globalUpper p0).y, h v = g v)
    (q0 : MonotoneSignedTrace g x z n sign) (i : ℕ)
    (hi : crossingOrder 0 (z - x) + 24 * (n : ℤ) = (i : ℤ)) :
    (globalUpper q0).toList = (globalUpper p0).toList ∧
      SelfAvoidingPathCrossingAtStartIndex g x n 0 sign i
        (globalUpper q0).toList := by
  refine ⟨globalUpper_toList_eq_of_eqOnUpper p0 heq q0, ?_⟩
  exact toList_selfAvoidingPathCrossingAtStartIndex (globalUpper q0) i hi

end MonotoneSignedTrace

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
