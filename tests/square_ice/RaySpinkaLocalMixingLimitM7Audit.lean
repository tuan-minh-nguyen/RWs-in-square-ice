import SquareIce.Probability.RaySpinkaLocalMixingLimitM7Client

/-!
Full-signature and kernel-axiom audit for all authored public objects in the
candidate module and its deterministic client.
-/
#check @SquareIce.RaySpinka.M7.FieldLaw
#print axioms SquareIce.RaySpinka.M7.FieldLaw
#check @SquareIce.RaySpinka.M7.FieldLaw.mk
#print axioms SquareIce.RaySpinka.M7.FieldLaw.mk
#check @SquareIce.RaySpinka.M7.FieldLaw.domain
#print axioms SquareIce.RaySpinka.M7.FieldLaw.domain
#check @SquareIce.RaySpinka.M7.FieldLaw.law
#print axioms SquareIce.RaySpinka.M7.FieldLaw.law
#check @SquareIce.RaySpinka.M7.RateFunction
#print axioms SquareIce.RaySpinka.M7.RateFunction
#check @SquareIce.RaySpinka.M7.RateFunction.mk
#print axioms SquareIce.RaySpinka.M7.RateFunction.mk
#check @SquareIce.RaySpinka.M7.RateFunction.nonneg
#print axioms SquareIce.RaySpinka.M7.RateFunction.nonneg
#check @SquareIce.RaySpinka.M7.RateFunction.nonincreasing
#print axioms SquareIce.RaySpinka.M7.RateFunction.nonincreasing
#check @SquareIce.RaySpinka.M7.RateFunction.tendsto_zero
#print axioms SquareIce.RaySpinka.M7.RateFunction.tendsto_zero

#check @SquareIce.RaySpinka.M7.FieldLaw.outsideRestriction
#print axioms SquareIce.RaySpinka.M7.FieldLaw.outsideRestriction
#check @SquareIce.RaySpinka.M7.FieldLaw.measurable_outsideRestriction
#print axioms SquareIce.RaySpinka.M7.FieldLaw.measurable_outsideRestriction
#check @SquareIce.RaySpinka.M7.FieldLaw.restriction
#print axioms SquareIce.RaySpinka.M7.FieldLaw.restriction
#check @SquareIce.RaySpinka.M7.FieldLaw.measurable_restriction
#print axioms SquareIce.RaySpinka.M7.FieldLaw.measurable_restriction
#check @SquareIce.RaySpinka.M7.FieldLaw.pad
#print axioms SquareIce.RaySpinka.M7.FieldLaw.pad
#check @SquareIce.RaySpinka.M7.FieldLaw.measurable_pad
#print axioms SquareIce.RaySpinka.M7.FieldLaw.measurable_pad
#check @SquareIce.RaySpinka.M7.FieldLaw.paddedLaw
#print axioms SquareIce.RaySpinka.M7.FieldLaw.paddedLaw
#check @SquareIce.RaySpinka.M7.FieldLaw.paddedLaw_toMeasure
#print axioms SquareIce.RaySpinka.M7.FieldLaw.paddedLaw_toMeasure
#check @SquareIce.RaySpinka.M7.FieldLaw.pad_restriction
#print axioms SquareIce.RaySpinka.M7.FieldLaw.pad_restriction
#check @SquareIce.RaySpinka.M7.FieldLaw.marginal
#print axioms SquareIce.RaySpinka.M7.FieldLaw.marginal
#check @SquareIce.RaySpinka.M7.FieldLaw.marginal_toMeasure
#print axioms SquareIce.RaySpinka.M7.FieldLaw.marginal_toMeasure
#check @SquareIce.RaySpinka.M7.FieldLaw.ambientMarginal
#print axioms SquareIce.RaySpinka.M7.FieldLaw.ambientMarginal
#check @SquareIce.RaySpinka.M7.FieldLaw.ambientMarginal_toMeasure
#print axioms SquareIce.RaySpinka.M7.FieldLaw.ambientMarginal_toMeasure
#check @SquareIce.RaySpinka.M7.FieldLaw.ambientMarginal_paddedLaw
#print axioms SquareIce.RaySpinka.M7.FieldLaw.ambientMarginal_paddedLaw
#check @SquareIce.RaySpinka.M7.FieldLaw.preimage_cylinder_pad
#print axioms SquareIce.RaySpinka.M7.FieldLaw.preimage_cylinder_pad
#check @SquareIce.RaySpinka.M7.FieldLaw.paddedLaw_cylinder_real
#print axioms SquareIce.RaySpinka.M7.FieldLaw.paddedLaw_cylinder_real

#check @SquareIce.RaySpinka.M7.LocallyMixing
#print axioms SquareIce.RaySpinka.M7.LocallyMixing
#check @SquareIce.RaySpinka.M7.locallyMixing_dist_marginal_real
#print axioms SquareIce.RaySpinka.M7.locallyMixing_dist_marginal_real
#check @SquareIce.RaySpinka.M7.cauchySeq_paddedLaw_cylinder_real
#print axioms SquareIce.RaySpinka.M7.cauchySeq_paddedLaw_cylinder_real
#check @SquareIce.RaySpinka.M7.exists_probabilityMeasure_tendsto_paddedLaw
#print axioms SquareIce.RaySpinka.M7.exists_probabilityMeasure_tendsto_paddedLaw
#check @SquareIce.RaySpinka.M7.eq_of_tendsto_paddedLaw
#print axioms SquareIce.RaySpinka.M7.eq_of_tendsto_paddedLaw
#check @SquareIce.RaySpinka.M7.exists_probabilityMeasure_tendsto_all_padding
#print axioms SquareIce.RaySpinka.M7.exists_probabilityMeasure_tendsto_all_padding
#check @SquareIce.RaySpinka.M7.tendsto_ambientMarginal_paddedLaw
#print axioms SquareIce.RaySpinka.M7.tendsto_ambientMarginal_paddedLaw
#check @SquareIce.RaySpinka.M7.eventually_ambientMarginal_paddedLaw_eq_original
#print axioms SquareIce.RaySpinka.M7.eventually_ambientMarginal_paddedLaw_eq_original
#check @SquareIce.RaySpinka.M7.exists_probabilityMeasure_limit_with_marginals
#print axioms SquareIce.RaySpinka.M7.exists_probabilityMeasure_limit_with_marginals

#check @SquareIce.RaySpinka.M7.integerBox
#print axioms SquareIce.RaySpinka.M7.integerBox
#check @SquareIce.RaySpinka.M7.mem_integerBox
#print axioms SquareIce.RaySpinka.M7.mem_integerBox
#check @SquareIce.RaySpinka.M7.integerBox_mono
#print axioms SquareIce.RaySpinka.M7.integerBox_mono
#check @SquareIce.RaySpinka.M7.exists_integerBox_cover
#print axioms SquareIce.RaySpinka.M7.exists_integerBox_cover
#check @SquareIce.RaySpinka.M7.card_integerBox
#print axioms SquareIce.RaySpinka.M7.card_integerBox
#check @SquareIce.RaySpinka.M7.locallyMixing_dist_integerBox_marginal_real
#print axioms SquareIce.RaySpinka.M7.locallyMixing_dist_integerBox_marginal_real

#check @SquareIce.RaySpinka.M7.Client.constantColorLaw
#print axioms SquareIce.RaySpinka.M7.Client.constantColorLaw
#check @SquareIce.RaySpinka.M7.Client.constantColorSequence
#print axioms SquareIce.RaySpinka.M7.Client.constantColorSequence
#check @SquareIce.RaySpinka.M7.Client.zero_rateFunction
#print axioms SquareIce.RaySpinka.M7.Client.zero_rateFunction
#check @SquareIce.RaySpinka.M7.Client.constantColorSequence_locallyMixing
#print axioms SquareIce.RaySpinka.M7.Client.constantColorSequence_locallyMixing
#check @SquareIce.RaySpinka.M7.Client.constantColorSequence_exhausts
#print axioms SquareIce.RaySpinka.M7.Client.constantColorSequence_exhausts
#check @SquareIce.RaySpinka.M7.Client.constantColor_limit
#print axioms SquareIce.RaySpinka.M7.Client.constantColor_limit
#check @SquareIce.RaySpinka.M7.Client.constantColor_limit_padding_zero_one_two
#print axioms SquareIce.RaySpinka.M7.Client.constantColor_limit_padding_zero_one_two
