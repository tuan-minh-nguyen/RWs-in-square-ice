import SquareIce.Probability.RaySpinkaCertifiedEvenDomain

set_option warningAsError true
set_option maxHeartbeats 800000

/-! Constant-level normalization of the genuine finite even domain obtained
from a certified enclosing loop.  The construction uses only graph filling and
the canonical alternating finite-height carrier, never a simple-polygon
representation. -/

namespace SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce SquareIce.RaySpinka FiniteAlternating
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Every nonempty finite lattice set has an internal vertex boundary.  A
vertex maximizing the first coordinate has its east neighbour outside. -/
lemma internalBoundary_nonempty {D : Finset V} (hD : D.Nonempty) :
    (internalBoundary D).Nonempty := by
  classical
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image D (fun z : V => z.1) hD
  have he : east v ∉ D := by
    intro he
    have hle := hmax (east v) he
    simp [east] at hle
  refine ⟨⟨v, hv⟩, ?_⟩
  rw [mem_internalBoundary]
  exact Or.inl he

/-- On a nonempty finite simply connected even domain, unit-step boundary
values divisible by six are all equal to one value divisible by six. -/
lemma exists_constant_boundary_height_six {E : Finset V}
    (hE : FiniteSimplyConnected E) (h : E → ℤ)
    (hstep : ∀ u v : E, ColoringAdjacent u.1 v.1 → |h u - h v| = 1)
    (hb : ∀ v ∈ internalBoundary E, EvenVertex v.1 ∧ h v % 6 = 0)
    (hne : E.Nonempty) :
    ∃ H : ℤ, H % 6 = 0 ∧ ∀ v ∈ internalBoundary E, h v = H := by
  obtain ⟨a, ha⟩ := internalBoundary_nonempty hne
  have hb' : ∀ v ∈ internalBoundary E,
      EvenVertex v.1 ∧ (h v : ZMod 3) = 0 := by
    intro v hv
    refine ⟨(hb v hv).1, ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (h v) 3).2
    have h6 : (6 : ℤ) ∣ h v := Int.dvd_of_emod_eq_zero (hb v hv).2
    exact dvd_trans (by norm_num) h6
  exact ⟨h a, (hb a ha).2,
    boundary_height_constant hE h hstep hb' a ha⟩

/-- A genuine level-six certified loop yields a filled admissible domain and
an exact canonical alternating `0/1` height after subtracting its single
constant boundary level.  The permitted predicate is strengthened only by
recording membership in the original circuit, so its level remains available.
The protected connected set is enclosed and avoids the internal boundary. -/
theorem exists_normalizedHeight01_of_certifiedLoop
    {F I : Finset V} {root a : V} {h : V → ℤ} {P : V → Prop}
    (γ : CertifiedLevelLoop h root 6)
    (hh : IsHeight h) (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (hcap : γ.enclosed ⊆ F) (hI : VertexConnected (I : Set V))
    (hr : root ∈ I) (hin : I ⊆ γ.enclosed)
    (havoid : ∀ v ∈ I, v ∉ γ.circuit)
    (hboundary : ∀ v ∈ γ.circuit, EvenVertex v ∧ P v) :
    ∃ (E : Finset V) (H : ℤ) (g : Height01 E),
      Admissible F root (fun v => P v ∧ v ∈ γ.circuit) E ∧
      I ⊆ E ∧ Disjoint I (bd E) ∧ H % 6 = 0 ∧
      (∀ v ∈ internalBoundary E, h v.1 = H) ∧
      (∀ v : E, g.1 v = h v.1 - H) := by
  have hboundary' : ∀ v ∈ γ.circuit,
      EvenVertex v ∧ (P v ∧ v ∈ γ.circuit) := by
    intro v hv
    exact ⟨(hboundary v hv).1, (hboundary v hv).2, hv⟩
  obtain ⟨E, hE, hIE, hIbd⟩ := exists_admissible_of_certifiedLoop
    γ hF ha hcap hI hr hin havoid hboundary'
  have hmem_bd (v : E) (hv : v ∈ internalBoundary E) : v.1 ∈ bd E :=
    Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hstep : ∀ u v : E, ColoringAdjacent u.1 v.1 →
      |h u.1 - h v.1| = 1 := by
    intro u v huv
    exact (isHeight_iff_adjacent h).mp hh u.1 v.1 huv
  have hb : ∀ v ∈ internalBoundary E, EvenVertex v.1 ∧ h v.1 % 6 = 0 := by
    intro v hv
    have he := hE.2.2.2 v.1 (hmem_bd v hv)
    exact ⟨he.1, γ.level v.1 he.2.2⟩
  obtain ⟨H, hH, hconst⟩ := exists_constant_boundary_height_six
    hE.2.2.1 (fun v : E => h v.1) hstep hb ⟨root, hE.2.1⟩
  let g : Height01 E := ⟨fun v => h v.1 - H, by
    constructor
    · intro u v huv
      change |h u.1 - H - (h v.1 - H)| = 1
      rw [show h u.1 - H - (h v.1 - H) = h u.1 - h v.1 by ring]
      exact hstep u v huv
    · intro v hv
      change h v.1 - H = parityHeight v.1
      rw [hconst v hv, sub_self]
      have he := hE.2.2.2 v.1 (hmem_bd v hv)
      simp [parityHeight, he.1]⟩
  exact ⟨E, H, g, hE, hIE, hIbd, hH, hconst, fun _ => rfl⟩

end
end SquareIce.RaySpinka.MaximalEvenDomain
