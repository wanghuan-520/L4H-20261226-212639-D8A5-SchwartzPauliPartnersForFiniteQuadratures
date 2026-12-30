# Exact criterion within the single-Gaussian polynomial class

Consider measurements of position and a finite set \(S\) of at least two distinct finite slopes, in the convention of the frozen target. Restrict each candidate state to
\[
 P(x-q)\exp\left(-\frac a2(x-q)^2+
 \frac {ib}2(x-q)^2+ip(x-q)\right),
 \qquad a>0,\quad q,b,p\in\mathbb R,
\]
with \(P\) a nonzero complex polynomial. The parameters may initially differ between the two states. There are orthogonal unit partners in this class if and only if some \(a>0\) and \(b\in\mathbb R\) satisfy
\[
 \frac{\arg\rho_s}{\pi}\in\mathbb Q\quad(s\in S),
 \qquad z_s=a-i(b+s),\qquad
 \rho_s=\frac{-i|z_s|}{z_s}.
\]
This is a statement about the restricted class. [Frozen target](https://github.com/lean4human/L4H-20261226-212639-D8A5-SchwartzPauliPartnersForFiniteQuadratures/blob/be420878bb0476c4ca7fc494b689443413cb22eb/lean/targets/proposition/Target.lean)

## Necessity

Almost-everywhere equality of the densities upgrades to pointwise equality by continuity. At position, the logarithm of the squared density for positive \(x\) sufficiently large equals
\[
 -a x^2+2aqx+2n\log x+O(1)
\]
for \(n=\deg P\). The coefficients of the quadratic, linear and logarithmic terms give the same \(a,q,n\) for both states. The leading polynomial coefficients have the same modulus and can be made equal by a common choice of relative phase.

At a slope \(s\), the Gaussian in angular Fourier frequency \(\omega=2\pi\xi-p-sq\) has parameter \(z_s=a-i(b+s)\), up to a unit phase from translation. The Fourier transform of each \(y^j\exp(-z_s y^2/2)\) is obtained by applying \(i^j\partial_\omega^j\) to \(\sqrt{2\pi/z_s}\exp(-\omega^2/(2z_s))\). The remaining polynomial has degree \(j\) and leading coefficient \((-i/z_s)^j\). Comparing quadratic and linear logarithmic growth of the two finite-slope densities gives equality of \((s+b)^2\) and equality of \(p+sq\) between the states. Two distinct slopes therefore give the same \(b,p\), and the entire outer Gaussian envelope is now common.

Let \(n\) be the common polynomial degree, \(c\) the common leading coefficient, and \(d<n\) the highest degree at which the two polynomials differ, with nonzero difference coefficient \(\delta\). Position equality gives \(\operatorname{Re}(c\overline\delta)=0\) from degree \(n+d\). At slope \(s\), the same comparison gives
\[
 \operatorname{Re}\bigl(c\overline\delta\,(-i/z_s)^{n-d}\bigr)=0.
\]
The omitted factor \(|1/z_s|^{2d}\) is positive. Since \(c\overline\delta\) is pure imaginary and nonzero, this forces \(\rho_s^{n-d}\in\mathbb R\) for every \(s\), giving the criterion. If there is no differing coefficient, the two states are proportional and cannot be orthogonal.

## Sufficiency

Choose \(N\ge1\) with \(\rho_s^N\) real for every \(s\). Take the normalized two Hermite modes
\[
 u(x)\propto e^{-(a-ib)x^2/2},\qquad
 v(x)\propto H_N(\sqrt a\,x)e^{-(a-ib)x^2/2},
\]
using positive real normalizers. Their orthogonality follows from the usual Hermite weight \(e^{-a x^2}\), since the common chirp cancels in the inner product. At a finite slope \(s\), the Fourier transform in angular frequency \(\omega=2\pi\xi\) is
\[
 \mathcal F[H_N(\sqrt a\,x)e^{-z_s x^2/2}](\xi)
 =\sqrt{2\pi/z_s}\,e^{-\omega^2/(2z_s)}
 \rho_s^N H_N(\sqrt a\,\omega/|z_s|).
\]
To check the identity, integrate the generating function \(e^{2t\sqrt a x-t^2}\) against the Fourier Gaussian. Completing the square leaves, after the common Gaussian factor, the exponential
\[
 \exp\left(-\frac{2i\sqrt a\,\omega}{z_s}t+\frac{\overline{z_s}}{z_s}t^2\right)
 =\exp\left(2\frac{\sqrt a\,\omega}{|z_s|}\rho_s t-(\rho_s t)^2\right).
\]
Comparing coefficients gives the claimed formula. The ratio of the two amplitudes is real after removing the common factor, both at position and at every finite slope. Thus \((u+iv)/\sqrt2\) and \((u-iv)/\sqrt2\) have the same squared moduli in every measured representation, and they are orthogonal unit Schwartz functions.

## Arithmetic obstruction and prior scope

If \(\arg\rho_s/\pi\in\mathbb Q\) for the finite set \(S\), take a common denominator \(N\). The numbers
\[
 \frac{b+s}{a}=-\cot(\arg\rho_s)
\]
all belong to a real subfield of \(\mathbb Q(\zeta_{4N})\), since cotangent is a rational expression in \(i\) and \(\rho_s^2\). Therefore each ratio \((s_2-s_0)/(s_1-s_0)\) of slope differences belongs to a real abelian number field. This excludes transcendental ratios and also non-Galois real cubic ratios such as \(\sqrt[3]{2}\). The latter exclusion uses that a subfield of an abelian Galois extension of \(\mathbb Q\) is itself Galois.

Jaming's Theorem 5.5 proves two-measurement uniqueness for polynomial multiples of the fixed standard Gaussian at suitable fractional Fourier orders, by comparison of leading coefficients. Carmeli and coauthors' §IV shows that for a particular four-direction configuration with transcendental cotangent, no symplectic change makes all angle differences rational multiples of \(\pi\). The argument above combines parameter recovery and the coefficient comparison, giving an exact criterion in the stated variable-parameter Gaussian-polynomial class. [Jaming, Theorem 5.5](https://arxiv.org/html/1009.3418#S5.Thmlemma5) · [Carmeli et al., §IV pp. 7–8](https://arxiv.org/pdf/1411.6874v1#page=8)
