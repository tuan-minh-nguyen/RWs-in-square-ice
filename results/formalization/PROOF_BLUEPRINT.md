# Proof of Theorem 1.1 and Corollary 1.2

We follow [the manuscript](../../paper/main.tex) under the [stated assumptions](DEPENDENCIES.md).
We prove both results for the same unrestricted rectangular torus limit $\pi$.
We give the detailed [Section 6 estimates](REMAINING_OBLIGATIONS.md#section-6)
and the [verification table](../../README.md#verification-status) separately.

## The spatial scale

We write $\bar{\mathbf s}_r$ for the amplitude defined through the cumulative
transverse energy in Section 6. For large $T$ we set

$$
a_T=\sqrt{T\bar{\mathbf s}_{\sqrt T}}.
$$

Using [the comparison with the height variance](../../SquareIce/Analysis/RealPlanarSourceNormalization.lean),
we prove $\bar{\mathbf s}_r\asymp\sqrt{\log r}$ and regular variation of
$a_T$ with exponent $1/2$. Below a fixed threshold $T_0$, we set
$a_T=\sqrt T(\log T)^{1/4}$ for $2\le T<T_0$.
In [PlanarNormalization](../../SquareIce/Analysis/PlanarNormalization.lean)
we prove the two-sided bound in Theorem 1.1 for every $T\ge2$.

## The compensated walk

We put $T_n=2^n$. We take a common checkerboard phase, one offset for each
grid and the stationary law of the augmented environment. We denote by
$\eta_t$ the augmented environment translated by the displacement $X_t$.
For each $n$ we take the cell corrector $u_n$ of Proposition 6.12. With
$\Phi$ the drift and $\mathcal G$ the generator of $\eta$, we put

$$
M_n(t)=X_t+u_n(\eta_t)-u_n(\eta_0)
-\int_0^t(\Phi+\mathcal G u_n)(\eta_s)\,\mathrm ds.
$$

For a fixed augmented environment we work under the quenched law of
the holding times and outgoing choices. We take their
[history up to time $t$](../../SquareIce/Analysis/PlanarRealTimeFiltration.lean).
We prove the [martingale and square martingale identities](../../SquareIce/Analysis/PlanarMartingale.lean).
For $i,j\in\{1,2\}$ we write $B_{n,ij}=\langle M_{n,i},M_{n,j}\rangle$.
Using polarization, we verify the [martingale property of the compensated
products](../../SquareIce/Analysis/PlanarScaledMartingale.lean) in the same
filtration. We prove continuity and predictability of each $B_{n,ij}$.

## Quenched convergence

We write $\mathbf P_{\widehat\omega}$ and $\mathbf E_{\widehat\omega}$
for probability and expectation with the augmented environment fixed.
Outside one null set, for each $m\in\mathbb N$ and $i,j\in\{1,2\}$, we prove

$$
\sup_{0\le t\le m}\left|
a_{T_n}^{-2}B_{n,ij}(T_nt)-t\,\mathbf 1_{\{i=j\}}
\right|\longrightarrow0
\quad\text{in }\mathbf P_{\widehat\omega}\text{-probability},
$$

$$
\mathbf E_{\widehat\omega}\sup_{0<t\le mT_n}
\frac{|\Delta M_n(t)|^2}{a_{T_n}^2}\longrightarrow0.
$$

We verify [the covariation limits](../../SquareIce/Analysis/PlanarCovariation.lean)
and [the maximal jump bound](../../SquareIce/Analysis/PlanarMartingalePath.lean).
Applying [Whitt, Theorem 2.1(ii)](https://doi.org/10.1214/07-PS122),
we obtain [the quenched Brownian limit](../../SquareIce/Analysis/PlanarInvariancePrinciple.lean)
for $a_{T_n}^{-1}M_n(T_n\,\cdot)$ on each compact time interval.

Using [the drift estimate](../../SquareIce/Analysis/PlanarDriftQuenched.lean)
and [the spatial corrector bound](../../SquareIce/Analysis/PlanarCorrectorSummability.lean),
we prove the [uniform approximation](../../SquareIce/Analysis/PlanarUniformApproximation.lean)

$$
a_{T_n}^{-1}\sup_{0\le t\le mT_n}|M_n(t)-X_t|\longrightarrow0
\quad\text{in }\mathbf P_{\widehat\omega}\text{-probability}.
$$

For $T_n\le T\le2T_n$ we take a subsequence along which $T/T_n$ converges.
Using regular variation and Brownian scaling, we prove convergence for
[arbitrary real times](../../SquareIce/Analysis/PlanarDyadicTransfer.lean).
We [integrate out the phase and offsets](../../SquareIce/Analysis/PlanarQipTransfer.lean)
and then integrate over $\pi$ for the annealed limit.

## Convergence on the half-line

Let $F$ be closed in $D([0,\infty),\mathbb R^2)$ with the $J_1$ topology.
Write $r_n$ for restriction to $[0,n]$ and $F_n=\overline{r_n(F)}$.
For $x\notin F$ we have $r_n(x)\notin F_n$ for all sufficiently large $n$.
Indeed, otherwise we could choose $n_k\ge k$ and $y_k\in F$ with
$J_1$ distance less than $1/k$ between $r_{n_k}(x)$ and $r_{n_k}(y_k)$
for every $k\ge2$. Extending the [time changes](../../SquareIce/Analysis/PlanarTimeChange.lean)
by the identity after $n_k$, we would have $y_k\to x$ in
[the half-line topology](../../SquareIce/Analysis/PlanarHalfLine.lean), contrary to $x\notin F$.

Write $Y_T(t)=X_{Tt}/a_T$. Under either law, we have for every integer $n\ge1$

$$
\limsup_{T\to\infty}\mathbf P(Y_T\in F)\le\mathbf P(r_n(B)\in F_n).
$$

Since $\mathbf 1_{F_n}(r_n(B))\to\mathbf 1_F(B)$, we obtain the
[closed-set inequality on the half-line](../../SquareIce/Analysis/PlanarProjectiveLimit.lean).
For the quenched limit we work throughout on the same set of environments
of full measure.

## Annealed second moments

For $T_n\le T\le2T_n$ we retain the grid at $T_n$. Write $\mathbb E$ for
annealed expectation. Using the [second-moment identity](../../SquareIce/Analysis/PlanarCovarianceIsometry.lean)
and the [mean-square error estimate](../../SquareIce/Analysis/PlanarCovarianceComparison.lean),
we prove

$$
a_T^{-2}\mathbb E[(p\cdot X_T)^2]\longrightarrow |p|^2,
\quad p\in\{e_1,e_2,(e_1+e_2)/\sqrt2\},
$$

where $e_1,e_2$ are the standard basis vectors of $\mathbb R^2$.
By polarization we obtain [the matrix limit](../../SquareIce/Analysis/PlanarCovariance.lean).
Taking the trace, we obtain $a_T^{-2}\mathbb E|X_T|^2\to2$.
We prove this result independently of the martingale functional central limit theorem.

We retain the [earlier calculations and proof plans](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/ded8618dc45198e06041f66be0aa27cc015b6561/results/formalization/PROOF_BLUEPRINT.md)
with the corresponding revision.
