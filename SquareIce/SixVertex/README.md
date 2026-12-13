# Six-vertex weights, transfer matrices and cylinder crossings

Of the modules in this directory, [the manuscript checks](../../tests/Manuscript.lean)
import only [LocalWeight.lean](LocalWeight.lean), through
[FiniteVolumeGibbs.lean](../FiniteVolumeGibbs.lean#L116-L161). In
[Section 2.1](../../paper/main.tex#L395-L411) we assign weights
$\mathsf a,\mathsf b,\mathsf c$ to the three pairs of local configurations
related by arrow reversal. At square ice all three weights equal one, so the
Gibbs law with prescribed boundary arrows is uniform.

We study the torus and cylinder below separately. For the planar crossing and
arm tails in [Proposition 3.4](../../paper/main.tex#L1109), we assume the
[estimates of Duminil-Copin, Kozlowski, Lammers and Manolescu](../DKKLM/README.md).

## Boundary conditions and partition functions

Fix a width $N>0$ and $0\le k\le N$. With $\mathsf a=\mathsf b=1$, we
[sum over horizontal arrows](FiniteRowTrace.lean#L380) in each row. We write
$T_k$ for the [transfer matrix](TransferMatrix.lean) restricted to rows with
$k$ up arrows. For $m$ rows of vertices we obtain the following identities.

| Boundary conditions | Partition function in sector $k$ |
| --- | --- |
| [Torus](SectorTrace.lean#L70), periodic in both directions, $m\ge1$ | We take the trace of $T_k^m$ and [sum over sectors](SectorEnsemble.lean#L36) for the unrestricted law. |
| [Cylinder](Cylinder/Sector.lean#L70), periodic horizontally, with free top and bottom | We sum all entries of $T_k^m$. For $\mathsf c\ge0$, we prove the [limit of the logarithmic partition function per face](Cylinder/Sector.lean#L157) as $m\to\infty$ at fixed width. |

On the even square torus, [half filling](Winding/WindingDictionary.lean#L154)
means $2k=N$, or equivalently zero horizontal winding. Conditioning further on
[equal numbers of left and right arrows in each column](../TorusLimit/BalancedConditioning.lean#L28),
we recover the [uniform law with both windings zero](Winding/BothWindingNormalizedBridge.lean#L64).

## Bethe equations at square ice

We follow [Duminil-Copin, Kozlowski, Krachun, Manolescu and Tikhonovskaia,
(15), (16), (19), (22) and Appendix A](https://arxiv.org/abs/2012.11675v2).

1. For $2k\le N$ we prove [existence and uniqueness of the real Bethe roots](Bethe/FiniteRoots.lean#L355).
   Assigning mass $1/N$ to each root, we [compare the resulting distribution
   function with that of the continuum density](Bethe/Condensation.lean#L130)
   of mass $k/N$. The uniform error is at most $3/(4N)$.
2. For even $k$ in this range, we construct a [positive eigenvector](Bethe/Perron.lean#L27)
   and [identify its eigenvalue](Bethe/Spectral.lean#L89) with the spectral
   radius of $T_k$. Combining the [logarithmic formula](Bethe/SpectralLog.lean#L137)
   and the [continuum estimate](Bethe/Quadratic.lean#L151), we prove a
   [quadratic free-energy bound](Bethe/FreeEnergy.lean#L57) in $k/N-1/2$
   for every even $k$ when $4\mid N$, with an [error tending to zero](Bethe/LogIntegral.lean#L357).

## Crossings on the balanced cylinder

We follow [Duminil-Copin, Karrila, Manolescu and Oulamara, Theorem 1.6 and
Section 4](https://doi.org/10.4171/JEMS/1436). On the cylinder we call the
sector $2k=N$ balanced. Its [height](Cylinder/Height.lean) is periodic.

Fix $N$ divisible by four, an even level spacing $K\ge4$ and an integer
$n\ge1$ with $2nK\le N$. Using [strip reversal](Cylinder/PathHeight.lean#L519)
and the free-energy estimate, we [bound from below](Cylinder/BetheFreeEnergy.lean#L64)
the probability of two vertical crossings whose heights differ by $nK$.
For all sufficiently tall cylinders we then [choose $2n$ bottom faces](Cylinder/AlternatingBethe.lean#L30)
for crossings at alternating heights zero and $K$.

We [reveal the components of heights at most one](Cylinder/ClusterRevelation.lean#L36)
meeting the zero starts. We [factor the conditional probability](Cylinder/ClusterSeparation.lean#L556)
over distinct unexplored components and [bound the product from below](Cylinder/AlternatingBethe.lean#L94)
for a suitable realisation. In [CylinderComponentLaw.lean](../DCKMO/Circuit/CylinderComponentLaw.lean#L516)
we identify each component law with a uniform planar height law.

## Lean sources

We adapted the row and winding conventions from
[PottsDiscontinuity-lean](https://github.com/zijie123123/PottsDiscontinuity-lean/tree/435fb57856860eda7a65c8fec9e5fb29eff2b46b)
([third-party notices](../THIRD_PARTY_NOTICES.md#further-wave-82-source-level-adaptations)).
The [Bethe vector construction](../BetheAnsatz/BetheFamily.lean) adapts
[asm-limit-shape](https://github.com/evgobmm/asm-limit-shape/tree/f21b45c8cce49f0710ca18be35f2a0efac2f9320)
under the [Apache 2.0 licence](../BetheAnsatz/LICENSE).
