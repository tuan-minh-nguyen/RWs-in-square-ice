import SquareIce.TorusLimit.WeightedAbsoluteHeightExteriorComparison
import SquareIce.TorusLimit.RootedPositiveComponents

/-!
# Independent audit of the rebuilt rescue-B modules

Run with `lean Audit.lean` from this directory.  It records the exact
statements of every significant result and the axioms each one depends on.
-/

open SquareIce Environment Environment.Torus
open SquareIce.TorusLimit

-- exact statements (the `#check` output is the audit record)

#print axioms SquareIce.TorusLimit.insertionComponentMap_eq_inserted_iff
#print axioms SquareIce.TorusLimit.inserted_touches_iff_exists_adjacent_touches
#print axioms SquareIce.TorusLimit.insertion_free_card_cases
#print axioms SquareIce.TorusLimit.insertion_oldProfile_average_no_contact_general
#print axioms SquareIce.TorusLimit.insertion_oldProfile_average_contact_general
#print axioms SquareIce.TorusLimit.raised_oldProfile_average_cases_general
#print axioms SquareIce.TorusLimit.oldComponent_eq_of_map_eq_of_ne_inserted
#print axioms SquareIce.TorusLimit.card_adjacentFree_le_of_ordered
#print axioms SquareIce.TorusLimit.card_adjacentFree_add_one_le_of_ordered_cross
#print axioms SquareIce.TorusLimit.insertionZeroMass_ordered_comparison
#print axioms SquareIce.TorusLimit.insertionOldZeroMass_eq_cases
#print axioms SquareIce.TorusLimit.insertionOldZeroMass_ordered_comparison
#print axioms SquareIce.TorusLimit.insertionOldZeroMass_ordered_of_new_contact

-- graph-component rescue module

#print axioms SquareIce.TorusLimit.card_components_add_le_card_inter_add_card_union
#print axioms SquareIce.TorusLimit.componentBridgeUnionEquiv
#print axioms SquareIce.TorusLimit.card_free_add_card_zero_add_one_eq_card_rooted
#print axioms SquareIce.TorusLimit.rootedComponent_eq_root_iff_touches
#print axioms SquareIce.TorusLimit.freeZeroRootedNonrootEquiv
#print axioms SquareIce.TorusLimit.rooted_reachable_root_of_touches

-- exact types

#check @SquareIce.TorusLimit.insertion_oldProfile_average_no_contact_general
#check @SquareIce.TorusLimit.insertion_oldProfile_average_contact_general
#check @SquareIce.TorusLimit.card_adjacentFree_le_of_ordered
#check @SquareIce.TorusLimit.card_adjacentFree_add_one_le_of_ordered_cross
#check @SquareIce.TorusLimit.insertionOldZeroMass_ordered_of_new_contact
#check @SquareIce.TorusLimit.card_free_add_card_zero_add_one_eq_card_rooted
#check @SquareIce.TorusLimit.card_components_add_le_card_inter_add_card_union
