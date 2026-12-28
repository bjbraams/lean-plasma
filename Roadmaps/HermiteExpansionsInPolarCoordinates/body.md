Add roadmap: Hermite expansions in polar coordinates
The polynomials orthogonal for the Gaussian measure on `ℝᵈ` have a Cartesian basis, products of Hermite polynomials, and a polar basis, a Laguerre polynomial in `|x|²/2` times a harmonic polynomial. This roadmap develops the passage between them, with all constants, for every `d ≥ 1`:

- the operator `𝓗 = exp(−Δ/2)` on polynomials over a commutative `ℚ`-algebra: it sends monomials to products of Hermite polynomials and `r^{2n}h` to `(−2)ⁿ n! L_n^{(l+d/2−1)}(r²/2) h`, commutes with substitutions along matrices with orthonormal rows, and carries the Fischer pairing to the Gaussian inner product;
- the polar Hilbert bases of the real and complex Gaussian `L²` and of `L²(ℝᵈ)`, with norms, and the change of basis;
- the joint eigenspaces of the number operator and the Laplacian of the sphere, and the eigenvalue `(−i)^{2n+l}` of the Fourier transform;
- the Laguerre generating function with a fixed parameter, the Hille–Hardy formula for every real parameter, and Mehler's kernel in polar coordinates;
- two Gaussian vectors: expansion coefficients under a rotation of the pair, over any commutative ring; integrals of a function of the difference; a barycentre independent of the difference, for any two covariance matrices, singular ones included;
- Rodrigues' formula in several variables, Cartesian Hermite tensors, and the explicit projection onto harmonic polynomials.

**Suppliers on main.**
- LaguerreJacobi §1.1 (explicit sum) and §1.3 (Rodrigues' formula), used in 3.3; §2.3 (orthogonality and norms), used in 2.1.
- OrnsteinUhlenbeckSemigroup §1.2: Mehler's formula in dimension `d` (3.3).
- SpecialFunctionsBessel §1.3: the function `I_a` (3.3).
- SpecialFunctionsHigherSpheres §3.3: the zonal harmonic (5.2).

No supplier is an open pull request.

**Ownership.** I searched the roadmaps on main at `ece7efb6978` and found no owner of a target. Neighbouring results that stay with their owners are listed in the Scope section, among them the heat polynomials in one variable (HeatEquationOnTheLineAndWidder §4.2), the Bessel-function treatment of the Fourier transform in polar coordinates (SpecialFunctionsHigherSpheres §4.6, SpecialFunctionsMotionGroupsBessel §§5.2, 5.3) and the case `n = 0` of 3.2 (GeometryOfNumbersAndQuadraticArithmetic §4.3). Nearest open roadmap pull requests: #3283 (fractional Fourier transform, one variable), #3282 (Segal–Bargmann space) and #7689 (semiclassical analysis). None is consumed, and none has the polar basis.

**Targets.**
- 25 Lean-named theorems, in 24 README bullets: 22 with a `sorry` proof, and 3 proved (`laplacian_pow_eq_zero`, `heatMap_eq_sum`, `jetPairing_normSq_mul`).
- 25 further bullets are targets of the same standing, stated in prose.
- All owned definitions are complete.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `f98bd9c`, `Suggested.lean` compiles with 22 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**Tau Ceti at the pin.** `Suggested.lean` imports `RingTheory/MvPolynomial/Harmonic`, `RingTheory/MvPolynomial/JetPairing/Basic`, `RingTheory/Polynomial/Laguerre/Basic` and `Analysis/Matrix/CovariancePseudoInverse`, and copies no definition from the library. The README's supplier contracts name the other results it uses.

**Related Tau Ceti work after the pin.**
- `Analysis/SpecialFunctions/Hermite/Mehler`: Mehler's formula in one variable, for complex `ρ`.
- `Probability/OrnsteinUhlenbeck/Mehler` and `…/Hermite`: Mehler's kernel in dimension `d`, and products of Hermite polynomials as eigenfunctions of the generator and of the semigroup.
- `Probability/Distributions/Gaussian/Hermite/Pi/StdGaussian`: the product Hermite basis for `stdGaussian`, which supplies the transport step in the route of 2.2.

I found none of the polar results in Tau Ceti main at `5b28ce2a597`.

**Open Mathlib pull requests** (nothing here waits for them): leanprover-community/mathlib4#41840, Hermite polynomials over any commutative ring, and leanprover-community/mathlib4#42724, their derivatives and generating function.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves without `sorry` the orthogonality and norms of the Laguerre polynomials with real parameter `a > −1`, and the radial integrals of 2.1 in dimension three.

**A misprint in a source.** The normalizing constant printed after (5.1.6) on p. 140 of Dunkl–Xu, second edition, is not correct. Section 2.1 gives the correct value, `(d/2)_{n−j}/j!`, with a check that separates the two.

**Checks.** The identities of 1.1–1.4, 2.1, 3.1, 4.1–4.3, 5.1 and 5.2 were verified in exact arithmetic for small `d` and degree, and 2.3, 3.2 and 3.3 numerically. Some statements are not taken from a source in the form given, and their proof routes deserve a reviewer's attention: the equivalence in 3.1, the extension of Hille–Hardy to all real parameters in 3.3, 4.2, and the converse in 4.3.

**AI assistance.** The subject and scope were set by the author for applications in plasma kinetic theory. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after an independent review of the draft and a second AI review.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
