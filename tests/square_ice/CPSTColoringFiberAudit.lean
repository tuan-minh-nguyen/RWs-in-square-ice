import SquareIce.TorusLimit.CPSTColoringFiber

/-!
Individual full-signature and axiom audit for every declaration introduced by
`CPSTColoringFiber.lean`.
-/

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.TorusLimit.CPST.isHomHeight_of_isHeight_of_even_origin
#print axioms SquareIce.TorusLimit.CPST.isHomHeight_of_isHeight_of_even_origin

#check @SquareIce.TorusLimit.CPST.existsUnique_homHeight_of_properColoring
#print axioms SquareIce.TorusLimit.CPST.existsUnique_homHeight_of_properColoring

#check @SquareIce.TorusLimit.CPST.exists_even_intCast_anchor
#print axioms SquareIce.TorusLimit.CPST.exists_even_intCast_anchor

#check @SquareIce.TorusLimit.CPST.coloring_surjective
#print axioms SquareIce.TorusLimit.CPST.coloring_surjective

#check @SquareIce.TorusLimit.CPST.coloring_verticalShift_three_mul
#print axioms SquareIce.TorusLimit.CPST.coloring_verticalShift_three_mul

#check @SquareIce.TorusLimit.CPST.coloring_eq_iff_existsUnique_verticalShift_three_mul
#print axioms SquareIce.TorusLimit.CPST.coloring_eq_iff_existsUnique_verticalShift_three_mul

#check @SquareIce.TorusLimit.CPST.map_verticalShift_three_ne_self
#print axioms SquareIce.TorusLimit.CPST.map_verticalShift_three_ne_self

#check @SquareIce.TorusLimit.CPST.exists_ne_probabilityMeasure_with_same_coloring_law
#print axioms SquareIce.TorusLimit.CPST.exists_ne_probabilityMeasure_with_same_coloring_law
