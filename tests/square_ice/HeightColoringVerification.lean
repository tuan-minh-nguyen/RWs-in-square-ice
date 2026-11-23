import SquareIce.HeightColoring

namespace SquareIce

/-- A concrete diagonal height used to test the construction. -/
def standardHeight (v : ℤ × ℤ) : ℤ := v.1 + v.2

 theorem standardHeight_isHeight : IsHeight standardHeight := by
  intro v
  constructor <;> simp [east, north, standardHeight]

/-- On the standard diagonal coloring, the two-axis lift is exactly the
expected diagonal height. -/
theorem lift_standardColor :
    lift (fun v ↦ ((standardHeight v : ℤ) : ZMod 3)) 0 = standardHeight := by
  let c : ℤ × ℤ → ZMod 3 := fun v ↦ ((standardHeight v : ℤ) : ZMod 3)
  have hc : IsProperColoring c := height_isProperColoring _ standardHeight_isHeight
  apply height_ext_of_mod_three (lift_isHeight c hc 0) standardHeight_isHeight
  · exact lift_color c hc 0 (by simp [c, standardHeight])
  · simp [c, standardHeight]

#check isHeight_iff_adjacent
#check isProperColoring_iff_adjacent
#check height_isProperColoring
#check existsUnique_height_of_properColoring
#check existsUnique_zero_height_of_properColoring

#print axioms colorIncrement_plaquette
#print axioms lift_east_coord
#print axioms lift_isHeight
#print axioms lift_color
#print axioms height_isProperColoring
#print axioms height_ext_of_mod_three
#print axioms existsUnique_height_of_properColoring
#print axioms existsUnique_zero_height_of_properColoring
#print axioms lift_standardColor

end SquareIce
