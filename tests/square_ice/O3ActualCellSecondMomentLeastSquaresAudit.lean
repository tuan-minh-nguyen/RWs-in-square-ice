import SquareIce.Analysis.O3ActualCellSecondMomentLeastSquares

open Lean Elab Command

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentLeastSquares.integral_sub_sq_eq_add_center_error_of_mean
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentLeastSquares.integral_sub_sq_eq_add_center_error_of_mean

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentLeastSquares.integral_cumulativeCellObservable_sub_sq_eq_canonicalMean_add_error
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentLeastSquares.integral_cumulativeCellObservable_sub_sq_eq_canonicalMean_add_error

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentLeastSquares.native_actualCoarse_canonicalMean_leastSquares_explicit_bounds
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentLeastSquares.native_actualCoarse_canonicalMean_leastSquares_explicit_bounds

run_cmd do
  let nsPrefix := "SquareIce.ComponentBandBridge.O3ActualCellSecondMomentLeastSquares."
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names name _ =>
    if name.toString.startsWith nsPrefix then names.push name else names
  let names := names.qsort fun a b => a.toString < b.toString
  for name in names do
    let some info := env.find? name | throwError "missing declaration {name}"
    let visibility := if isPrivateName name then "private" else if name.isInternalDetail then "generated" else "public"
    let kind := match info with
      | .axiomInfo _ => "axiom-declaration"
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque-declaration"
      | .quotInfo _ => "quotient"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
    logInfo m!"DECL|{visibility}|{kind}|{name}"
