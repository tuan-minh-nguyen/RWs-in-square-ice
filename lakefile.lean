import Lake

open Lake DSL

package rws_in_square_ice

require "leanprover-community" / "mathlib" @ git
  "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib SquareIce where
  globs := #[`SquareIce.+]

lean_lib Carleson where
  globs := #[`Carleson.+]

lean_lib PicksTheorem where
  globs := #[`PicksTheorem.+]
