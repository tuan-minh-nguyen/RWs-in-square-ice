/-
Adapted from evgobmm/asm-limit-shape, commit
f21b45c8cce49f0710ca18be35f2a0efac2f9320, ASMLimitShape/Definitions.lean.
Licensed under Apache-2.0; see LICENSE in this directory.
Changes: retained only the parameter type and square-ice angle.
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

set_option warningAsError true

noncomputable section
namespace ASM.Paper

abbrev Plane := ℝ × ℝ
def alpha : ℝ := Real.pi / 3

end ASM.Paper
