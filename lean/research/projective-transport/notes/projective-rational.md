# Finite quadrature families with rational projective coordinates

The frozen file has SHA-256 `5e514c203f32aca7b219ceae3ef68b85189f9e42eee1e8430cf3798961276a5a`. Put \(u=s/(2\pi)\) for its finite parameter, so the measurement amplitude on a Schwartz representative is \(A_u f=\mathcal F[e^{i\pi u x^2}f]\), where the Fourier transform is in cycles. Write \(A_\infty f=f\). All the identities below hold pointwise for the continuous Schwartz representatives, so they imply the almost-everywhere law equalities in the frozen target. [Frozen target](https://github.com/lean4human/L4H-20261226-212639-D8A5-SchwartzPauliPartnersForFiniteQuadratures/blob/be420878bb0476c4ca7fc494b689443413cb22eb/lean/targets/proposition/Target.lean)

## Rational directions

Let \(U\subset\mathbb Q\cup\{\infty\}\) be finite, and let \(N\ge2\). For each \(p/q\in U\) with \(q>0\), consider the continuous torus map
\[
 (x,\xi)\longmapsto 2p x+2q\xi\pmod1.
\]
Choose \(N\) points in \((0,1)^2\) with pairwise distinct images for every one of these maps and pairwise distinct first coordinates. After each choice the forbidden set for the next point is a finite union of straight lines in the square. Continuity and finiteness give small neighborhoods of the selected points with pairwise disjoint images for every map and for the first-coordinate projection. Choose nonzero smooth bumps \(B_j\) compactly supported in these neighborhoods.

For \(0\le x<1\) and \(k\in\mathbb Z\), define
\[
 h_j(x+k)=\int_0^1 B_j(x,\xi)e^{2\pi i k\xi}\,d\xi .
\]
Every \(x\)-derivative of these coefficients decays faster than any inverse power of \(|k|\), uniformly in \(x\), by integration by parts in \(\xi\). The pieces are zero near each cell endpoint, so they assemble to Schwartz functions. Parseval gives \(\|h_j\|_2=\|B_j\|_2\), which is nonzero. Their position supports are disjoint because their first-coordinate projections are disjoint. Normalize \(h_j\) in \(L^2\).

In \(A_{p/q}h_j(\eta)\), split the input \(t\) as \(t=x+k\) with \(0\le x<1\). The factor depending on \(k\) is
\[
 e^{i\pi(p/q)k^2}e^{-2\pi i k(\eta-(p/q)x)}.
\]
The first factor has period \(2q\), so it is a finite sum of characters \(e^{2\pi i k\ell/(2q)}\). Substitution and absolute convergence show that the corresponding inner sums are evaluations of \(B_j(x,\eta-(p/q)x-\ell/(2q))\), periodically in the second variable. If such a term is nonzero, then \(2q\eta\pmod1\) lies in the image of \(\operatorname{supp}B_j\) under the stated torus map. This proves disjoint amplitude supports for the \(N\) functions in every measured direction. The functions
\[
 f_m=N^{-1/2}\sum_{j=0}^{N-1}e^{2\pi i mj/N}h_j,
 \qquad m=0,\ldots,N-1,
\]
are orthonormal because the \(h_j\) are orthonormal. Disjoint supports make their squared amplitude moduli equal to \(N^{-1}\sum_j|A_u h_j|^2\) in every direction of \(U\). This is the smooth-bump form of the Andreys–Jaming support construction already discussed in the public issue. [Andreys–Jaming, Corollary II.3 and proof](https://arxiv.org/pdf/1501.03905v1#page=8) · [Public rational-slope construction](https://github.com/lean4human/L4H-20261226-212639-D8A5-SchwartzPauliPartnersForFiniteQuadratures/issues/2#issuecomment-8131370980)

## Changes of projective coordinate

Writing \(C_b f(x)=e^{i\pi b x^2}f(x)\) and \(D_a f(x)=\sqrt a f(ax)\) for \(a>0\), ordinary change of variables gives
\[
 A_u(C_bD_a f)(\xi)=a^{-1/2}A_{(u+b)/a^2}f(\xi/a).
\]
The position direction in this identity stays position, with the same dilation of both position densities. Conjugation gives \(A_u\overline f(\xi)=\overline{A_{-u}f(-\xi)}\), and similarly preserves equality of position densities. These operations preserve Schwartz regularity and orthonormality.

For the inversion \(u\mapsto-1/u\), when \(u\ne0\),
\[
 A_u(\mathcal F f)(\xi)=
 |u|^{-1/2}e^{i\pi\operatorname{sgn}(u)/4}e^{-i\pi\xi^2/u}
 A_{-1/u}f(\xi/u).
\]
Indeed, insert \(e^{-\pi\epsilon y^2}\) in the outer Fourier integral. Fubini then applies since \(f\in L^1\), and the Gaussian Fourier kernel is
\[
 (\epsilon-iu)^{-1/2}
 \exp\!\left(-\frac{\pi(\xi+x)^2}{\epsilon-iu}\right).
\]
Its modulus is bounded by \(|u|^{-1/2}\), because \(\operatorname{Re}(1/(\epsilon-iu))\ge0\). Dominated convergence with \(f\) on the kernel side and \(\mathcal F f\) on the original side gives the identity, after expanding \((\xi+x)^2\). For \(u=0\), \(A_0\mathcal F f=f(-\cdot)\). For \(u=\infty\), \(A_\infty\mathcal F f=A_0f\). Fourier transformation preserves the Schwartz class and orthonormality.

Positive affine transformations, sign reversal and inversion generate real projective transformations of \(\mathbb R\cup\{\infty\}\). Namely, for \(c\ne0\),
\[
 \frac{a u+b}{c u+d}=\frac ac+\frac{ad-bc}{c^2}\left(\frac{-1}{u+d/c}\right).
\]
Thus any finite family projectively equivalent to a subset of \(\mathbb Q\cup\{\infty\}\) admits arbitrarily large finite orthonormal families of Schwartz states with a common law in the prescribed directions. Choose any three distinct measured directions to define a chart sending them to \(0,1,\infty\). The criterion is that every other direction has rational coordinate in that chart. Changing the three anchoring directions gives the same criterion, since the additional transformation between rational triples has rational coefficients.

As an example, take normalized finite slopes
\[
 \left\{0,1,\sqrt2,\frac{2\sqrt2}{1+\sqrt2}\right\}.
\]
The map \(u\mapsto(1-\sqrt2)u/(u-\sqrt2)\) sends these to \(0,1,\infty,2\), respectively. The ratio of the first two nonzero slopes is \(\sqrt2\), so no affine chart alone can make their two differences from zero rational. The example follows from the projective transport combined with the smooth Zak construction. This written reduction uses the same symplectic covariance underlying the published triple result. [Carmeli–Heinosaari–Schultz–Toigo, Proposition 4](https://arxiv.org/pdf/1411.6874v1#page=6)

Fang–Hou v1 proves existence of orthogonal partners for arbitrary finite families in \(L^2\). Its §5.4 explicitly leaves finite oscillator energy and Schwartz regularity open in the construction. The projective criterion still restricts the measured family, and the expanded construction here is a written proof. [Fang–Hou v1 §5.4](https://arxiv.org/html/2612.01046v1#S5.SS4)
