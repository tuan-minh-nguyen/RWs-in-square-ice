# From the stationary resolvent to the invariance principle

For the final statements, start with [PlanarLocalLimit.lean](PlanarLocalLimit.lean).
We prove `rectangular_quenched_invariance_principle` and
`rectangular_annealed_second_moments` with the same deterministic normalisation.
In [tests/Main.lean](../../tests/Main.lean) we check the two conclusions together.
For the intermediate results, see
[tests/Manuscript.lean](../../tests/Manuscript.lean).

## Guide to the proofs

We collect the results on [trial fields](PlanarTrialEstimates.lean),
[comparison of responses](PlanarMassiveComparison.lean),
[the cell maximum](PlanarCellMaximum.lean) and
[the main theorems](PlanarLocalLimit.lean) in this directory.
In [Contraction](Contraction/) we first prove the fixed-cutoff estimates for
measurable heights. For the [finite-range heights](../Components/Radius/RadiusCutoffCellData.lean)
the required second moments are finite, so we obtain the same constants.

| Topic | Proofs |
| --- | --- |
| Environment viewed from the walk | [Resolvent](Resolvent/) and [reversible energy](Reversible/) |
| Fourier estimates | [Heat equation](Heat/), [multipliers](Multipliers/), [derivatives of the symbols](Multipliers/Symbols/) and [low frequencies](Multipliers/LowFrequency/) |
| Height increments | [Circuits](Circuits/), [height spectrum](HeightSpectrum/) and [spectral estimates](SpectralEstimates/) |
| Variational problems | [Finite cells](FiniteCell/), [contraction](Contraction/) and [two copies of a cell joined along the boundary](JoinedCell/) |
| Choice of scales | [Comparison of cutoffs](Comparison/), [massive response](MassiveResponse/) and [normalisation](Normalization/) |
| The walk on the plane | [Occupation estimates](Occupation/), [drift](Drift/), [martingale estimates](Martingale/) and [the invariance principle](InvariancePrinciple/) |

## [Section 2](../../paper/main.tex#L376) and [Section 3](../../paper/main.tex#L663)

In [FiniteResolvent.lean](Resolvent/FiniteResolvent.lean) we differentiate the tilted resolvent
along each axis and prove `greenKubo_finite_coordinates_real`. For Theorem 2.2
we identify the resolvent trace with the scaled Laplace transform of the second
moment in [NonzeroTiltTimeHessian.lean](../Probability/NonzeroTiltTimeHessian.lean).

For the scale decomposition, see [component signs and potentials](../TorusLimit/README.md).
We estimate band and cutoff moments in
[`exists_planarBand_and_cutoff_moment_bounds_of_source`](../Components/Radius/RealPlanarRadiusMoments.lean)
and prove [local mixing](../RaySpinka/README.md) in
[`conditionalLocalMixing_of_arm_bound`](../RaySpinka/Section3ColoringLimit.lean). In
[ShortCellAveraging.lean](Comparison/ShortCellAveraging.lean) we apply local mixing
to bound the mean square deviation of the average cell matrix from its expectation.

In [RealAnnulus.lean](Circuits/RealAnnulus.lean) we also prove a separate
comparison of real and lattice annuli under a conditional bound for each
prescribed sign. For the main theorems we work with the union of the two
orders of opposite signs in [UnpinnedCircuit.lean](Circuits/UnpinnedCircuit.lean).

## [Section 4](../../paper/main.tex#L1612) and [Section 5](../../paper/main.tex#L1827)

| Result | Where to read the proof |
| --- | --- |
| Propositions 4.1–4.2 | We prove the variational formula [`schurResponse_isGreatest`](MassiveResponse/MassiveResponseComparison.lean). For the stationary model, see [the massive response](../InfiniteVolume/README.md). |
| Lemmas 4.3–4.4 | We prove the [two stream bounds](../InfiniteVolume/PhaseStreamEstimates.lean). For both correctors we control translated differences of the gradient uniformly in the mass for $1<p<\infty$ in [StreamGradientEqMul3FiniteP.lean](Multipliers/StreamGradientEqMul3FiniteP.lean). |
| Proposition 5.1 | We prove the dual minimum, the matrix order and the residual energy identity in [CellDualityGrid.lean](FiniteCell/CellDualityGrid.lean). |
| Proposition 5.2 | We prove [`exists_measurable_fixedCutoff_uniform_contraction`](Contraction/FixedCutoffUniform.lean) under the height and matrix moment bounds. |
| Proposition 5.3 | We compute the [change of data under a constant height shift](FiniteCell/CellPerturbation.lean) and bound the effect of oscillation in [`celosc2_grid`](FiniteCell/CellGridPerturbation.lean). |

## [Section 6](../../paper/main.tex#L2261)

In [`rectangular_section_six_inputs`](Normalization/RateLimit.lean) we collect the sign, circuit,
crossing, arm and mixing estimates for the same law. See the [external assumptions](../../README.md#external-assumptions) for the rectangular
limit, uniqueness of the colouring law, stationarity of the diamond limit
and the two bounds on the unpinned spin law. From the conditional arm bound
we [derive the loop estimate for one annulus](../RaySpinka/Estimates/FourCircuits.lean#L110).

| Result | Where to read the proof |
| --- | --- |
| Propositions 6.1–6.2 | We compare the mean cell matrices over [short](Comparison/ShortRadiusComparison.lean) and [long](Comparison/LongRadiusComparison.lean) intervals of radii. |
| Lemmas 6.3–6.5 | We estimate the [transverse energy](Comparison/LongBandMoment.lean) and choose common parameters for the scalar estimate and the insertion of cell correctors in [`exists_planar_scalar_and_insertion`](PlanarTrialEstimates.lean). |
| Propositions 6.6–6.7 | We prove [large-scale cell bounds](Normalization/ScaleComparison.lean) and [compare the cell and massive responses](PlanarMassiveComparison.lean). |
| Proposition 6.8 | In [RealPlanarSourceNormalization.lean](HeightSpectrum/RealPlanarSourceNormalization.lean) we compare the cutoff energy at radius $r$ with twice the second moment of the height increment from the origin to $(\lfloor r\rfloor,0)$. |
| Proposition 6.9 and Lemma 6.10 | We prove [`exists_rectangular_rate_one`](Normalization/RateLimit.lean). For holomorphy in the symmetric coefficient and bounds on compact subsets of the right half-plane, see [GridComplexCellBound.lean](FiniteCell/GridComplexCellBound.lean). |
| Lemma 6.11 and Proposition 6.12 | We prove the [cell maximum estimate](PlanarCellMaximum.lean) and the [divergence identities](Occupation/LocalExtension.lean). We state the local estimates for the rectangular limit in [`exists_rectangular_local_estimates`](PlanarLocalLimit.lean). |
| Proposition 6.13 and Lemma 6.14 | We prove [`planar_occupation_estimate`](Occupation/OccupationEstimate.lean) and [`planar_drift_estimate`](Drift/DriftEstimate.lean) at the same cutoff. |

For the eighth moment of the integrated divergence, we first bound the
[forward current](Occupation/ForwardCurrentMoments.lean). We then
[reverse the path](Occupation/ActualCurrentMoments.lean) on each event
of a fixed number of jumps.

For the final convergence argument, we verify the [martingale hypotheses](InvariancePrinciple/InvariancePrinciple.lean),
apply [`whittPlanarFCLT`](Martingale/MartingaleFCLT.lean) and pass to the
[Skorokhod space on the half-line](InvariancePrinciple/InfiniteLimit.lean).
