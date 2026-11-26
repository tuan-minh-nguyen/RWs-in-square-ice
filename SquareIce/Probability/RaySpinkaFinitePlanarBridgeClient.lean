import SquareIce.Probability.RaySpinkaFinitePlanarBridge

namespace SquareIce.RaySpinkaGeneralHeight.FiniteEdgeClient

open SquareIce SimpleGraph

/-- Two adjacent vertices, the smallest domain on which lifting gives a
non-constant height. -/
def edgeDomain : Set (ℤ × ℤ) := {(0, 0), (1, 0)}

private def o : edgeDomain := ⟨(0, 0), by simp [edgeDomain]⟩
private def e : edgeDomain := ⟨(1, 0), by simp [edgeDomain]⟩

private def out (v : ℤ × ℤ) (hv : v ∉ edgeDomain) : ↥edgeDomainᶜ := ⟨v, hv⟩

private lemma not_mem_of_y_ne {v : ℤ × ℤ} (hy : v.2 ≠ 0) : v ∉ edgeDomain := by
  intro hv
  simp [edgeDomain, Prod.ext_iff] at hv
  omega

private lemma not_mem_of_x_ne {v : ℤ × ℤ} (hx₀ : v.1 ≠ 0) (hx₁ : v.1 ≠ 1) :
    v ∉ edgeDomain := by
  intro hv
  simp [edgeDomain, Prod.ext_iff] at hv
  omega

private lemma mem_domain_cases {v : ℤ × ℤ} (hv : v ∈ edgeDomain) :
    v = (0, 0) ∨ v = (1, 0) := by
  simpa [edgeDomain] using hv

private lemma origin_ne_east : (0, 0) ≠ (1, 0) := by decide

private theorem edgeDomain_connected : (latticeGraph.induce edgeDomain).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨o, fun w => ?_⟩
  rcases w with ⟨w, hw⟩
  rcases mem_domain_cases hw with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    exact Or.inl rfl

private theorem horizontalReach_east (y x : ℤ) (hy : y ≠ 0) (n : ℕ) :
    (latticeGraph.induce edgeDomainᶜ).Reachable
      (out (x, y) (not_mem_of_y_ne hy))
      (out (x + n, y) (not_mem_of_y_ne hy)) := by
  induction n with
  | zero =>
      simpa only [Nat.cast_zero, add_zero] using
        (SimpleGraph.Reachable.refl (out (x, y) (not_mem_of_y_ne hy)))
  | succ n ih =>
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      change ColoringAdjacent (x + (n : ℤ), y) (x + ((n + 1 : ℕ) : ℤ), y)
      apply Or.inl
      apply Prod.ext <;> simp [east]
      omega

private theorem horizontalReach (y x z : ℤ) (hy : y ≠ 0) :
    (latticeGraph.induce edgeDomainᶜ).Reachable
      (out (x, y) (not_mem_of_y_ne hy))
      (out (z, y) (not_mem_of_y_ne hy)) := by
  rcases le_total x z with hxz | hzx
  · let n := (z - x).toNat
    have hn : (n : ℤ) = z - x := Int.toNat_of_nonneg (by omega)
    have h := horizontalReach_east y x hy n
    convert h using 1 <;> simp [out, n, hn]
  · let n := (x - z).toNat
    have hn : (n : ℤ) = x - z := Int.toNat_of_nonneg (by omega)
    have h := (horizontalReach_east y z hy n).symm
    convert h using 1 <;> simp [out, n, hn]

private theorem verticalReach_north (x y : ℤ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (n : ℕ) :
    (latticeGraph.induce edgeDomainᶜ).Reachable
      (out (x, y) (not_mem_of_x_ne hx₀ hx₁))
      (out (x, y + n) (not_mem_of_x_ne hx₀ hx₁)) := by
  induction n with
  | zero =>
      simpa only [Nat.cast_zero, add_zero] using
        (SimpleGraph.Reachable.refl (out (x, y) (not_mem_of_x_ne hx₀ hx₁)))
  | succ n ih =>
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      change ColoringAdjacent (x, y + (n : ℤ)) (x, y + ((n + 1 : ℕ) : ℤ))
      apply Or.inr
      apply Or.inr
      apply Or.inl
      apply Prod.ext <;> simp [north]
      omega

private theorem verticalReach (x y z : ℤ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    (latticeGraph.induce edgeDomainᶜ).Reachable
      (out (x, y) (not_mem_of_x_ne hx₀ hx₁))
      (out (x, z) (not_mem_of_x_ne hx₀ hx₁)) := by
  rcases le_total y z with hyz | hzy
  · let n := (z - y).toNat
    have hn : (n : ℤ) = z - y := Int.toNat_of_nonneg (by omega)
    have h := verticalReach_north x y hx₀ hx₁ n
    convert h using 1 <;> simp [out, n, hn]
  · let n := (y - z).toNat
    have hn : (n : ℤ) = y - z := Int.toNat_of_nonneg (by omega)
    have h := (verticalReach_north x z hx₀ hx₁ n).symm
    convert h using 1 <;> simp [out, n, hn]

private theorem complement_reachable_to_anchor (v : ℤ × ℤ) (hv : v ∉ edgeDomain) :
    (latticeGraph.induce edgeDomainᶜ).Reachable (out v hv)
      (out (0, 1) (not_mem_of_y_ne (by norm_num))) := by
  by_cases hy : v.2 = 0
  · have hx₀ : v.1 ≠ 0 := by
      intro hx
      apply hv
      simp [edgeDomain, Prod.ext_iff, hx, hy]
    have hx₁ : v.1 ≠ 1 := by
      intro hx
      apply hv
      simp [edgeDomain, Prod.ext_iff, hx, hy]
    have hvertical := verticalReach v.1 v.2 1 hx₀ hx₁
    have hhorizontal := horizontalReach 1 v.1 0 (by norm_num)
    have hstart : out v hv = out (v.1, v.2) (not_mem_of_x_ne hx₀ hx₁) := by
      apply Subtype.ext
      change v = (v.1, v.2)
      exact Prod.ext rfl (by simpa using hy)
    rw [hstart]
    exact hvertical.trans hhorizontal
  · have hfirst := horizontalReach v.2 v.1 (-1) hy
    have hvertical := verticalReach (-1) v.2 1 (by norm_num) (by norm_num)
    have hhorizontal := horizontalReach 1 (-1) 0 (by norm_num)
    have hstart : out v hv = out (v.1, v.2) (not_mem_of_y_ne hy) := by
      apply Subtype.ext
      rfl
    rw [hstart]
    exact (hfirst.trans hvertical).trans hhorizontal

private theorem edgeDomain_complement_connected :
    (latticeGraph.induce edgeDomainᶜ).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨out (0, 1) (not_mem_of_y_ne (by norm_num)), ?_⟩
  rintro ⟨v, hv⟩
  exact (complement_reachable_to_anchor v hv).symm

private theorem edgeDomain_finiteSimplyConnected : IsFiniteSimplyConnected edgeDomain :=
  ⟨by simp [edgeDomain], edgeDomain_connected, edgeDomain_complement_connected⟩

/-- The linear proper colouring whose lift is not constant on the domain. -/
def edgeColor (v : edgeDomain) : ZMod 3 := ((v.1.1 + v.1.2 + 1 : ℤ) : ZMod 3)

private theorem edgeColor_proper : IsProperColoringOn edgeDomain edgeColor := by
  intro v w hvw
  rcases v with ⟨v, hv⟩
  rcases w with ⟨w, hw⟩
  rcases mem_domain_cases hv with rfl | rfl <;>
    rcases mem_domain_cases hw with rfl | rfl <;>
    simp_all [edgeColor, ColoringAdjacent, east, north, Prod.ext_iff] <;> decide

/-- A closed out-and-back walk, used below to check the actual `Walk` API. -/
private def edgeLoop : (latticeGraph.induce edgeDomain).Walk o o :=
  (show (latticeGraph.induce edgeDomain).Adj o e from Or.inl rfl).toWalk.append
    (show (latticeGraph.induce edgeDomain).Adj e o from Or.inr (Or.inl rfl)).toWalk

private theorem edgeLoop_curl : walkIntegral
    (fun x y : edgeDomain => colorIncrement (edgeColor x) (edgeColor y)) edgeLoop = 0 :=
  colorCurlFreeOn_isFiniteSimplyConnected edgeDomain_finiteSimplyConnected edgeColor
    edgeColor_proper edgeLoop

/-- The bridge supplies a non-constant anchored height, with its second value
forced to be `5` rather than the inconsistent alternative `3`. -/
theorem anchored_height_two_values :
    ∃ h : edgeDomain → ℤ, IsHeightOn edgeDomain h ∧
      h o = 4 ∧ h e = 5 ∧ ∀ v, ((h v : ℤ) : ZMod 3) = edgeColor v := by
  have hc : ((4 : ℤ) : ZMod 3) = edgeColor o := by decide
  have hfree : ColorCurlFreeOn edgeDomain edgeColor :=
    colorCurlFreeOn_isFiniteSimplyConnected edgeDomain_finiteSimplyConnected
      edgeColor edgeColor_proper
  obtain ⟨h, hh, hho, hcolor⟩ :=
    (exists_heightOn_iff_colorCurlFreeOn edgeDomain_connected.preconnected edgeColor_proper
      o 4 hc).mpr hfree
  have habs : |h e - h o| = 1 := by
    simpa only [abs_sub_comm] using hh (v := e) (w := o)
      (show ColoringAdjacent (e : ℤ × ℤ) o from Or.inr (Or.inl rfl))
  have hstep : h e - h o = 1 ∨ h e - h o = -1 := abs_one_cases habs
  have he : h e = 5 := by
    rcases hstep with hstep | hstep
    · omega
    · have heq : h e = 3 := by omega
      have hc_e := hcolor e
      rw [heq] at hc_e
      norm_num [edgeColor, e] at hc_e
      exact False.elim ((by decide : (3 : ZMod 3) ≠ 2) hc_e)
  exact ⟨h, hh, hho, he, hcolor⟩

end SquareIce.RaySpinkaGeneralHeight.FiniteEdgeClient
