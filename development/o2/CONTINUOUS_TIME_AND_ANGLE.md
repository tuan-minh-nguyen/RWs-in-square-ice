# O2: remaining continuous-time and angular identifications

This note records mathematical arguments, not successful Lean elaboration.
The companion submissions extend O2ActualCurrentMoments and O2SpectralTraceLimit.
No change to O1, O3, the root imports, the pinned dependencies or the manuscript
is made. The existing O2 audit covers the two modified modules.

## Completed-arrival estimate on the actual stationary law

Let \(\widehat\pi\) be the stationary augmented law (including the fair
checkerboard phase and, when needed, the uniform offset), and let \(Y_k\)
be the environment at the \(k\)-th arrival. Let \(G_k\) be the holding time
after that arrival, \(S_k=\sum_{j<k}G_j\), and \(N_t=\max\{k:S_k\le t\}\).
In the actual rate-two construction the sequence of holding times is
independent of the entire discrete walk and its initial augmented environment;
each holding time is exponential of rate two.

The jump transition operator is
\[
 P f=\tfrac12\sum_{e=\pm e_1,\pm e_2} c_e T_e f.
\]
The translations preserve the augmented law. By the ice rule,
\(\sum_e T_{-e}c_e=2\). Consequently, for bounded measurable \(f\),
\[
 \int P f\,d\widehat\pi
 =\tfrac12\int f\sum_e T_{-e}c_e\,d\widehat\pi
 =\int f\,d\widehat\pi .
\]
The same proof applies to the adjoint rates in qfb. Induction gives
\(\mathcal L(Y_k)=\widehat\pi\) for every deterministic \(k\). This needs
a client on the actual fair augmented law, not only a fixed-arrow law.

For the current \(V\), put
\[
 B(y)=\sum_{i=1}^2\bigl(|V_i(y)|+|T_{-e_i}V_i(y)|\bigr),
 \quad b_8=\int B^8\,d\widehat\pi.
\]
By convexity and translation invariance,
\[
 b_8\le 4^7\sum_{i=1}^2\int
       (|V_i|^8+|T_{-e_i}V_i|^8)\,d\widehat\pi
 \le 2\cdot 4^7\int |V|^8\,d\widehat\pi .
\]
Here \(|V|\) is the Euclidean norm (the last inequality uses
\(|V_1|^8+|V_2|^8\le |V|^8\)).

Write \(D_k\) for the raw completed innovation in the existing module and
\(M_k=\sum_{j<k}D_j\). Its deterministic pointwise bound is
\[
 |D_k|\le (1+G_k)B(Y_k).
\]
By the product law, stationarity of \(Y_k\), and the eighth moment of an
exponential variable,
\[
 \mathbf E|D_k|^8\le K b_8,\qquad
 K=\mathbf E(1+G_0)^8<\infty .
\]
The existing quenched conditional cancellation can be integrated over
the augmented initial law. For a block starting at deterministic index
\(l\), the Taylor linear term for \(M_{l+k}-M_l\) cancels on the same
completed-arrival filtration (the shifted process is still a martingale).
For bounded \(V\), all needed finite-index moments are integrable.
Using O2DiscreteEighthMoment and O2DyadicPathMaximum after this annealed
integration, we obtain for all integers \(n\ge1\)
\[
 \mathbf E\max_{0\le k\le n}|M_k|^8\le C n^4 b_8.
\]
Do not apply the deterministic-count quenched estimate with an alleged
uniform quenched eighth moment equal to \(K b_8\): the uniform estimate
is annealed. Either prove the martingale under the joint law or integrate
its Taylor cancellation before using the scalar recurrence.

## Random arrival count: no sixteenth moment

Fix \(t\ge1\) and \(n_0=\lceil8t\rceil\). On \(\{N_t\le n_0\}\),
the deterministic-count estimate controls the maximum up to \(N_t\).
On the complementary event, for every \(k\le N_t\),
\[
 |M_k|\le \sum_{j<N_t}(1+G_j)B(Y_j)
 \le (N_t+t)\max_{j<N_t}B(Y_j)
\]
since \(S_{N_t}\le t\). For \(N_t=0\), the completed maximum is zero.
This is the deterministic prefix estimate submitted in
O2ActualCurrentMoments. Conditioning on the complete holding-time sequence,
using independence of the discrete walk and the holding times, we obtain
\[
 \mathbf E\left[\max_{k\le N_t}|M_k|^8\mathbf1_{\{N_t>n_0\}}\right]
 \le b_8\mathbf E[(N_t+t)^8N_t\mathbf1_{\{N_t>n_0\}}].
\]
This estimate does not assume independence of the completed martingale and
the Poisson count. It uses independence only for \(Y_j\) and the holding times.

The count has the rate-two Poisson law. For \(n>8t\),
\((n+t)^8n\le C n^9\le C' e^{n/2}\). Therefore
\[
 \begin{aligned}
 \mathbf E[(N_t+t)^8 N_t\mathbf1_{\{N_t>n_0\}}]
 &\le C'e^{-4t}\mathbf E e^{N_t}\\
 &=C'\exp\{-[4-2(e-1)]t\}\le C'.
 \end{aligned}
\]
In the last line \(e\) denotes the base of the natural logarithm.
Combining the two events, we obtain
\(\mathbf E\max_{k\le N_t}|M_k|^8\le C t^4 b_8\).
The same argument with \(1+t\) works for \(0\le t<1\).
The exponential bound can alternatively be established using the independent
gap product and Markov's inequality for the arrival times, if the exact
Poisson moment-generating-function client is not already available.

## Unfinished holding intervals

Let \(M_s^V\) be the compensated current of qfb and \(q_V\) its compensator
density. For \(S_k\le s<S_{k+1}\),
\[
 M_s^V=M_k-(s-S_k)q_V(Y_k),\qquad |q_V|\le B.
\]
Hence
\[
 \sup_{s\le t}|M_s^V|^8
 \le 2^7\max_{k\le N_t}|M_k|^8
     +2^7\sum_{k\ge0}\mathbf1_{\{S_k\le t\}}G_k^8 B(Y_k)^8 .
\]
Using Tonelli, independence of \(G_k\) from the previous holding times,
and independence of the complete discrete walk from all holding times,
\[
 \begin{aligned}
 \mathbf E\sum_{k\ge0}\mathbf1_{\{S_k\le t\}}G_k^8 B(Y_k)^8
 &= b_8\,\mathbf E G_0^8\sum_{k\ge0}\mathbf P(S_k\le t)\\
 &= b_8\,\mathbf E G_0^8(1+2t).
 \end{aligned}
\]
The unfinished interval is retained at the terminal time. In particular,
the proof cannot use the completed-arrival martingale evaluated at \(N_t\)
as though \(N_t\) were an independent deterministic index.
We conclude
\[
 \mathbf E\sup_{s\le t}|M_s^V|^8\le C(1+t)^4\mathbf E|V|^8 .
\]

For general \(V\in L^8\), use componentwise clipping and apply the bound
to differences of clipped fields. The compensated processes converge in
expected eighth power of the uniform path distance on each fixed horizon.
Equivalently, on almost every finite-jump path, the finitely many visited
current values are finite, and all signed jumps and time integrals of the
clipped field eventually equal those of the given field. Fatou then gives
the same inequality. The reversed walk has total rate two and the same
stationary law; use the actual adjoint rates and the left-limit convention
in qfb, not a second unrelated forward process.

## qlow8 application

With \(w=(T^{-1}+H)^{-1}v_{R,i}\), take \(V=\nabla w/2\).
For fixed \(m>0\), applying qfb on \([0,mT]\), the preceding two
maximal estimates and stationarity, for \(T\ge1\) we have
\[
 \mathbf E\sup_{s\le mT}\left|\int_0^s v_{R,i}(\eta_u)\,du\right|^8
 \le C_m\left(\|w\|_8^8+T^4\|\nabla w\|_8^8\right).
\]
For the first term, Jensen gives
\[
 \mathbf E\left(T^{-1}\int_0^{mT}|w(\eta_u)|\,du\right)^8
 \le m^8\|w\|_8^8 .
\]
The other term follows from the three path values on the right of qfb;
the left limits of the reversed path are bounded by its path supremum.
Using the existing qlowmul and the dyadic splitting,
\(\|\nabla w\|_8\le C\ell_T\) and
\(\|w\|_8\le C\sqrt T\,\ell_T\), we get
\(C_m T^4\ell_T^8\). The qtnorm comparison gives the literal qlow8.
The comparison of the physical scale and actual infinite-band
resolvent must be verified, not assumed as part of qlow8.

## Angular normalization and the trace

The unit torus coordinate \(x\in(\mathbb R/\mathbb Z)^2\) corresponds
to the manuscript angle \(\theta=2\pi x\in(\mathbb R/2\pi\mathbb Z)^2\).
The normalized Haar measure corresponds to
\((2\pi)^{-2}d\theta\), not \(d\theta\). Under this pushforward the
Fourier characters are unchanged:
\(e^{2\pi i z\cdot x}=e^{i z\cdot\theta}\).
Thus the existing covariance polynomial is the density with respect to
normalized Haar, and the manuscript density with respect to ordinary
angle Lebesgue measure is that polynomial divided by \((2\pi)^2\).
The spectral measure itself has no extra constant.

Put \(a=|e^{-i\theta_1}-1|^2/4\) and
\(b=|e^{-i\theta_2}-1|^2/4\). Then
\(a=\sin^2(\theta_1/2)\), \(b=\sin^2(\theta_2/2)\).
The negative-character convention gives the complex conjugates of
the manuscript symbols, so their squared moduli agree exactly.
Since \(|e^{-i\theta_j}+1|^2=4-|e^{-i\theta_j}-1|^2\),
\[
 |A_1|^2+|A_2|^2=16(a+b-2ab),\quad
 \Lambda=4(a+b).
\]
For \(a+b>0\),
\[
 m_{\rm tr}=4(1-2ab/(a+b)),\qquad
 4-\Lambda/2\le m_{\rm tr}\le4.
\]
The lower bound follows from \(4ab\le(a+b)^2\).
At zero frequency the ratio is zero; the lower bound is not valid there.
The exact algebraic identity and lower bound are submitted in
O2SpectralTraceLimit. A literal angle pushforward/Haar client and the
zero-atom identification on the actual band spectral measure are still
required. Use the finite covariance density to remove the zero atom, not
the mere assumption that the field is centered.

## Lean acceptance and remaining integration

- Prove actual augmented discrete-time stationarity, joint-law martingale
  cancellation and its deterministic block estimates, reusing the existing
  audited rate-two clock and forward/backward identities.
- Connect the deterministic prefix estimates to the random arrival count,
  Poisson tail and unfinished holding-time sums. Verify measurability,
  Tonelli and the independence of the clocks from the entire skeleton.
- Prove the real-time compensated-current identity at every time with
  a common path version, including reversal and clipping.
- Connect qlowmul, qtnorm, the actual infinite-band series and qlow8.
- Check the angular pushforward, density and trace on the actual regularized
  cutoff, and all manuscript clients; retain explicit cited hypotheses.
- Compile and audit all modules, with no nonstandard axioms. This note
  is not evidence of any of these Lean checks passing.

References: the manuscript, Proposition qoccup and Lemma
lem:quenched.drift (qlowmul and qlow8); the existing
TiledCorrectorForwardJumpCompensation source and O2 development modules.
The alternative clock proof uses only the actual rate-two product
construction, the elementary Poisson exponential moment, and the
discrete eighth-moment recurrence already submitted in O2.
