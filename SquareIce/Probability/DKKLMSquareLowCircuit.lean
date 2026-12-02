import SquareIce.Probability.DKKLMSquareEnclosure
import SquareIce.TorusLimit.DKKLMIntermediateLevelGeometry

set_option warningAsError true

/-!
# The exact low circuit on the DKKLM square boundary

The ordinary height-100 estimate needs a low surrounding circuit before the
intermediate-level construction can start.  On the canonical enlarged square,
all configurations with zero even boundary have height exactly zero on the
explicit `squareEvenBoundaryWalk`.  This is stronger than an unsigned
`abs h ≤ 1` assertion: after any global extension agreeing with the finite
configuration on its domain, the walk is an actual exact-level signed
agreement circuit at level zero.

This module proves that deterministic low-circuit input.  It does not prove
the ordinary-to-intermediate level-set construction or a positive 44-level
count.
-/

open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaPlanarFKG
open SquareIce.DKKLMIntermediateLevelGeometry

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit

open SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- Every vertex of the canonical even boundary is an even selected face. -/
lemma evenFace_of_mem_squareEvenBoundary {a m : ℤ} {z : Lattice}
    (hz : z ∈ squareEvenBoundary a m) : EvenFace z := by
  rcases hz with hz | hz
  · exact hz.1
  · exact hz.2

/-- The exact zero boundary forces height zero at every canonical even
boundary face. -/
lemma squareEvenZeroBoundary_apply_zero {a m : ℤ}
    (g : SignedHom (squareEvenZeroBoundary a m).data)
    (z : squareEvenDomainFaces a m) (hz : z.1 ∈ squareEvenBoundary a m) :
    g.1.1 z = 0 := by
  exact ((squareEvenZeroBoundary a m).signedCondition_data_iff g.1).mp g.2 z hz

/-- A global height extending a square-zero-boundary configuration is zero at
every vertex of the canonical even boundary walk. -/
lemma squareEvenBoundaryWalk_eq_zero_of_extension {a : ℤ} {m : ℕ} (hm : Odd m)
    (f : Lattice → ℤ) (g : SignedHom (squareEvenZeroBoundary a (m : ℤ)).data)
    (hfg : ∀ z (hz : z ∈ squareEvenDomainFaces a (m : ℤ)),
      f z = g.1.1 ⟨z, hz⟩)
    {z : Lattice} (hz : z ∈ squareEvenBoundaryWalk a m) : f z = 0 := by
  have hzB : z ∈ squareEvenBoundary a (m : ℤ) :=
    mem_squareEvenBoundary_of_mem_walk a m hm hz
  have hzD : z ∈ squareEvenDomainFaces a (m : ℤ) :=
    squareEvenBoundary_subset_squareEvenDomainFaces a (m : ℤ) hzB
  rw [hfg z hzD]
  exact squareEvenZeroBoundary_apply_zero g ⟨z, hzD⟩ hzB

/-- The canonical even boundary has spin `signPow 0 = 1` under every global
extension of a square-zero-boundary configuration. -/
lemma evenSpin_squareEvenBoundaryWalk_eq_one_of_extension {a : ℤ} {m : ℕ}
    (hm : Odd m) (f : Lattice → ℤ)
    (g : SignedHom (squareEvenZeroBoundary a (m : ℤ)).data)
    (hfg : ∀ z (hz : z ∈ squareEvenDomainFaces a (m : ℤ)),
      f z = g.1.1 ⟨z, hz⟩)
    {z : Lattice} (hz : z ∈ squareEvenBoundaryWalk a m) : evenSpin f z = 1 := by
  rw [evenSpin, squareEvenBoundaryWalk_eq_zero_of_extension hm f g hfg hz]
  norm_num [signPow]

private lemma diagonalAdjacent_of_abs_eq_one {u v : Lattice}
    (huv : |v.1 - u.1| = 1 ∧ |v.2 - u.2| = 1) : DiagonalAdjacent u v := by
  rw [diagonalAdjacent_iff_coords]
  have hx := abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp huv.1
  have hy := abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp huv.2
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

/-- **The missing exact low circuit.**  The explicit canonical square
boundary is a signed agreement circuit at exact level zero for every global
height extending a configuration of the actual square zero-boundary law. -/
theorem exactLevelAgreementCircuit_squareEvenBoundaryWalk_zero {a : ℤ}
    {m : ℕ} (hm : Odd m) (f : Lattice → ℤ)
    (g : SignedHom (squareEvenZeroBoundary a (m : ℤ)).data)
    (hfg : ∀ z (hz : z ∈ squareEvenDomainFaces a (m : ℤ)),
      f z = g.1.1 ⟨z, hz⟩) :
    ExactLevelAgreementCircuit f 0 (squareEvenBoundaryWalk a m) := by
  have hlen : 5 ≤ (squareEvenBoundaryWalk a m).length := by
    simp only [squareEvenBoundaryWalk, List.length_map, List.length_range]
    obtain ⟨k, hk⟩ := hm
    omega
  have hsigned : SignedAgreementCircuit f 1 (squareEvenBoundaryWalk a m) := by
    refine ⟨?_, (squareEvenBoundaryWalk_endpoints a m hm).1.trans
      (squareEvenBoundaryWalk_endpoints a m hm).2.symm,
      squareEvenBoundaryWalk_nodup_dropLast a m hm, hlen⟩
    refine ⟨List.forall_iff_forall_mem.mpr ?_, ?_⟩
    · intro z hz
      exact ⟨evenFace_of_mem_squareEvenBoundary
          (mem_squareEvenBoundary_of_mem_walk a m hm hz),
        evenSpin_squareEvenBoundaryWalk_eq_one_of_extension hm f g hfg hz⟩
    · have hc := squareEvenBoundaryWalk_isChain a m hm
      rw [List.isChain_iff_getElem] at hc ⊢
      intro i hi
      have huv := hc i hi
      refine ⟨diagonalAdjacent_of_abs_eq_one huv, ?_, ?_⟩
      · exact evenFace_of_mem_squareEvenBoundary
          (mem_squareEvenBoundary_of_mem_walk a m hm
            (List.getElem_mem (l := squareEvenBoundaryWalk a m) (n := i) (by omega)))
      · rw [evenSpin_squareEvenBoundaryWalk_eq_one_of_extension hm f g hfg
            (List.getElem_mem (l := squareEvenBoundaryWalk a m) (n := i) (by omega)),
          evenSpin_squareEvenBoundaryWalk_eq_one_of_extension hm f g hfg
            (List.getElem_mem (l := squareEvenBoundaryWalk a m) (n := i + 1) hi)]
  exact ⟨by simpa using hsigned, fun z hz =>
    squareEvenBoundaryWalk_eq_zero_of_extension hm f g hfg hz⟩

/-- The identical canonical list has both the exact low signed-circuit
certificate and its established Jordan enclosure.  The enclosure is stated in
the native face-centre `diagonalWalkTrace` coordinates; the proof does not
silently identify it with a different polygon. -/
theorem exists_squareEvenBoundary_zeroCircuit_enclosure {a : ℤ} {m : ℕ}
    (hm : Odd m) (f : Lattice → ℤ)
    (g : SignedHom (squareEvenZeroBoundary a (m : ℤ)).data)
    (hfg : ∀ z (hz : z ∈ squareEvenDomainFaces a (m : ℤ)),
      f z = g.1.1 ⟨z, hz⟩) :
    let r : ℝ × ℝ := ((a : ℝ) + 1, (a : ℝ) + 1)
    ∃ (u : squareEvenBoundary a (m : ℤ))
      (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u),
      p.IsCycle ∧ p.support.map Subtype.val = squareEvenBoundaryWalk a m ∧
      ExactLevelAgreementCircuit f 0 (squareEvenBoundaryWalk a m) ∧
      r ∈ boundedComplement (diagonalWalkTrace p) := by
  dsimp only
  obtain ⟨u, p, hp, hsupport⟩ := exists_squareEvenBoundaryDiagonalCycle a m hm
  refine ⟨u, p, hp, hsupport,
    exactLevelAgreementCircuit_squareEvenBoundaryWalk_zero hm f g hfg, ?_⟩
  exact (faceCentre_mem_closed_boundedRegion_iff hm p hp hsupport).1

/-- The level-zero circuit is in particular a positive signed agreement
circuit, with no unsigned-height substitution. -/
theorem signedAgreementCircuit_squareEvenBoundaryWalk_one {a : ℤ}
    {m : ℕ} (hm : Odd m) (f : Lattice → ℤ)
    (g : SignedHom (squareEvenZeroBoundary a (m : ℤ)).data)
    (hfg : ∀ z (hz : z ∈ squareEvenDomainFaces a (m : ℤ)),
      f z = g.1.1 ⟨z, hz⟩) :
    SignedAgreementCircuit f 1 (squareEvenBoundaryWalk a m) := by
  have C := exactLevelAgreementCircuit_squareEvenBoundaryWalk_zero hm f g hfg
  simpa using C.1

end SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit
