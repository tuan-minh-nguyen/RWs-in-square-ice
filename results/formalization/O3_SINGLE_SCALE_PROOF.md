# Fixed-cutoff contraction without a telescoping sequence

This note records the mathematical argument underlying the new O3 submissions.
It uses the manuscript's cell spaces and weighted pairings. It is not a
compiler certificate. The manuscript is unchanged.

## 1. Separate primal difference energy (celstr)

Write \(W_U=R_U-F_U\), and define \(W_Q\) at the same datum \(P=(p,q)\).
The actual dual difference-energy identity is
\[
D:=\sum_Q m_Q P\cdot\mathbf A(Q)P-P\cdot\mathbf A(U)P
=\nu\sum_Qm_Q\|W_U|_Q-W_Q\|_Q^2,
\qquad m_Q=|Q|/|U|.
\]
Under the simultaneous replacement \(h\mapsto-h,\ q\mapsto-q\), the
minimizing potential field is unchanged and the residual changes sign,
by the audited `CellSignSymmetry.primalMinimizer_neg_fluxReflection`
and the definition of the residual. The coarse quadratic form at the
reflected datum is unchanged. Applying the same dual identity to the
reflected problem, we obtain
\[
D=\nu\sum_Qm_Q\|(F_U+R_U)|_Q-(F_Q+R_Q)\|_Q^2.
\]
Adding these two equalities and applying the parallelogram identity
in each local edge space, we obtain exactly celstr:
\[
D=\nu\sum_Qm_Q
  (\|F_U|_Q-F_Q\|_Q^2+\|R_U|_Q-R_Q\|_Q^2).
\]
No glued global flux is constructed. The source is O3PrimalGap.lean.

## 2. The actual local adjoint pairing

Let \(L=3^n,\ r=3^m\), and let \(U\) be the square of side \(L\)
partitioned into squares \(Q\) of side \(r\).
Let \(J^Q=-(\nu I-\mathcal K_{h,Q})(W_U|_Q)\). For any global edge field
\(V\), using the defining weighted edge pairing and the unique ownership
of every plaquette, we obtain the exact identity
\[
\langle V,J^U\rangle_U
=\sum_Qm_Q\langle V|_Q,J^Q\rangle_Q.
\]
Here \(J^U=-(\nu I-\mathcal K_{h,U})W_U\).
This identity does not identify \(J^Q\) with \(J^U|_Q\).
It follows from the already submitted sum_tileAdjointPairing,
which itself follows from the literal weighted partition and the
plaquette form. In each local edge space, split into the constant
mean and the centered field. Using Cauchy--Schwarz twice, the
exact norm partition, and the stream-operator bound \(2H_n\),
we obtain
\[
|\langle V,J^U\rangle_U|
\le \|V\|_U
  \Big(\sum_Qm_Q|(J^Q)_Q|^2\Big)^{1/2}
 +(\nu+2H_n)\|W_U\|_U
  \Big(\sum_Qm_Q\|V|_Q-(V)_Q\|_Q^2\Big)^{1/2}.
\]
Unlike the proof in the manuscript, there is no replacement of
global flux means by local flux means and hence no boundary
comparison or multiscale summation.

## 3. Normalized polynomial cutoff

For \(L\ge2\), put
\[
b_L(i)=\frac{i(L-i)}{L^2},\quad
c_L=\frac{L^2-1}{6L^2},\quad
\chi(i,j)=\frac{b_L(i)b_L(j)}{c_L^2}.
\]
Using the original trapezoidal weights, we obtain
\[
(\chi)_U=1,\qquad 0\le\chi\le4,\qquad
|\nabla_e\chi|\le16/L.
\]
The cutoff vanishes on the boundary. The additional support restriction
in the manuscript is unnecessary for the product test and the energy
comparison. If \(Q\) has side \(r\), compare the positive-edge gradient
with its two-component value at the lower-left vertex of \(Q\).
The first-difference formula for \(b_L\) and the product rule give
\[
\max_{e\subset Q}|\nabla_e\chi-(\nabla\chi)(x_Q)_e|
\le96r/L^2,\qquad
\max_{e\subset Q}|\chi_e-\chi(x_Q)|\le32r/L.
\]
The weighted mean of the \(\chi(x_Q)\) differs from one by at most
\(32r/L\), by the exact vertex partition.

On the good event, let \(z\) be a centered potential with
\(\nabla z=W_U\). Using celpoin on \(U\) and on the side-\(r\) cells
with the smaller side \(3^a\), we obtain
\[
\|z\|_U^2\le C^2L^2\nu\bar{\mathbf s}^{-1}\|W_U\|_U^2,\quad
\sum_Qm_Q\|z-(z)_Q\|_Q^2
 \le C^2r^2\nu\bar{\mathbf s}^{-1}\|W_U\|_U^2.
\]
Indeed, \(3^a/r\le\nu/\bar{\mathbf s}\le
\sqrt{\nu/\bar{\mathbf s}}\) under the manuscript's scale hypothesis
(up to the fixed constant in that hypothesis).
Let \(V_e=z_e\nabla_e\chi\). Using the exact endpoint average estimate
and the local constant approximation, we obtain
\[
\bar{\mathbf s}\|V\|_U^2\le (200C)^2\nu\|W_U\|_U^2,\qquad
\bar{\mathbf s}\sum_Qm_Q\|V|_Q-(V)_Q\|_Q^2
 \le(200C)^2(r/L)^2\nu\|W_U\|_U^2.
\]
Thus, writing \(E_n=\nu\|W_U\|_U^2\) and
\(F_m=\sum_Qm_Q\bar{\mathbf s}^{-1}|(J^Q)_Q|^2\),
we obtain from the actual localized product test and its skew estimate
\[
L_n:=\nu\langle\chi_eW_U,W_U\rangle_U
\le 200C\sqrt{E_n}\sqrt{F_m}
 +(200C+64)(r/L)(1+2H_n/\nu)E_n
\]
on the good event. The last skew term uses \(r\ge1\).
This is the one-scale replacement for celtel, with no
\(3^{-n/2}\) error. See O3SingleScaleContraction,
O3PolynomialCutoff, and O3SingleScaleLocalized.

## 4. Expected energy comparison and contraction

Let \(g_j=\mathbb E[\nu\|W_{\square_j}\|^2]\), at the manuscript's
normalized datum \(P=(\bar{\mathbf s}^{-1/2}p,\bar{\mathbf s}^{1/2}p)\).
By stationarity and the exact dual gap, we obtain
\[
\mathbb E[D]=g_m-g_n\ge0.
\]
Using the local flux comparison and the Euclidean normalized coarse
operator error, we obtain
\[
\mathbb E[\mathbf1_{\mathcal E} F_m]
\le4C_0(g_m-g_n)+4\varepsilon^2|p|^2.
\]
The factor four in the first term uses the exact dual difference
identity rather than its weaker factor-two consequence.

For the lower bound on localization, use the **same** side-\(r\)
partition. At a local edge, \(|W_Q|^2\le
2|W_U|^2+2|W_Q-W_U|^2\). Multiplying by the nonnegative cutoff
edge average and using its bound by four and its difference from
\(\chi(x_Q)\), we obtain
\[
\sum_Qm_Q\chi(x_Q)\nu\|W_Q\|_Q^2
\le2L_n+8D+(32r/L)\sum_Qm_Q\nu\|W_Q\|_Q^2.
\]
Taking expectations, using stationarity and the mean estimate for
\(\chi(x_Q)\), we obtain
\[
(1-64r/L)g_m\le2\mathbb E L_n+8(g_m-g_n).
\]
For \(r/L\le1/128\) (e.g. \(b_0=5\)), we obtain
\[
g_n\le4\mathbb E L_n+16(g_m-g_n).
\]
These statements are submitted in O3CutoffEnergyComparison and
O3LocalizedExpectation.

Finally, applying Cauchy--Schwarz to the one-scale localization
bound, using the flux expectation and \(0\le L_n\le4E_n\) on
the complementary event, we obtain
\[
\begin{split}
\mathbb E L_n
&\le 200C\sqrt{g_n}\sqrt{4C_0(g_m-g_n)+4\varepsilon^2|p|^2}\\
&\quad +(200C+64)(r/L)
 \big(g_n+2\nu^{-1}\|H_n\|_2\|E_n\|_2\big)
 +4\|E_n\|_2\,\mathbb P(\mathcal E^c)^{1/2}.
\end{split}
\]
At the normalized datum, \(E_n=P\cdot\mathbf A(U)P-2|p|^2\);
hence \(\|E_n\|_2\le2|p|^2 M_n\).
Using \(g_n\le g_m\le g_{n_0}\), we obtain the hypothesis of
the scalar_contraction theorem, with the smaller error
\[
C(1+M_n)|p|^2
 \big[(r/L)(1+\nu^{-1}\|H_n\|_2)
       +\mathbb P(\mathcal E^c)^{1/2}\big].
\]
Applying Young's inequality, we obtain the celdec conclusion (with
the \(3^{-n/2}\) term unnecessary).

The final paragraph is a mathematical assembly, not yet a certified
Lean declaration. The literal nesting of the a-level and m-level
partitions must be connected to the two celpoin inputs, stationarity
and integrability must be instantiated on the intended law, and the
last expectation and scalar absorption must be assembled in Lean.
The actual short and wide cutoff comparisons, scale induction and
rate theorem are not asserted by this note.
