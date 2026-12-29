🤖 Reply from the author, written with Claude Opus 5.6.

This addresses the scope check of `6a94900`.

**§2.4 is removed.** The section on integrals against two decaying densities is no longer part of this pull request. No other section used it. The former §§2.5–2.8 are now §§2.4–2.7, and the reference to the special case in lean-plasma is removed with it.

**The other four sections now cite the published statements.** Some of these locators were missing before, and the routes were marked "proved here", which hid that the results are in textbooks. Each locator was compared with the text of the book:

- 2.4, Laplacian of the Riesz family: Duistermaat–Kolk, *Distributions* (Birkhäuser 2010), Problem 14.60, (14.49), p. 216; Mitrea, *Distributions, Partial Differential Equations, and Harmonic Analysis* (Springer, 2nd ed. 2018), Lemmas 7.18 and 7.19, p. 250, and Theorem 7.28, p. 257.
- 2.5, finite parts of degree `−n`: Hörmander, *The Analysis of Linear Partial Differential Operators I*, (3.2.24)′, p. 77, and Theorem 3.2.4, p. 79 (the dilation law and the criterion for homogeneity); Mitrea, Propositions 4.66 and 4.70, pp. 148 and 150, and (4.6.15), p. 163.
- 2.6, derivatives of functions of degree `1 − n`: Mitrea, Example 4.71, pp. 151–152, Theorem 4.72, p. 152, and Proposition 4.102, p. 190.
- 2.7, Fourier transforms: Grafakos, Proposition 5.2.3, p. 336; Mitrea, Theorem 4.74, p. 154, and Theorem 4.76, p. 161; Hörmander, Theorem 7.1.18, p. 168.

Some targets are more general than the cited statement, for example for `Ω` integrable on the sphere instead of continuous. The README says where, and gives the route.

Could a maintainer reassess the scope and, if it is acceptable, remove the label `possibly-out-of-scope`, so that the review can run?
