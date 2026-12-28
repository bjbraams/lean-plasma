# Roadmap: quadratic functionals with singular endpoints

**Summary.** The equation `(f u')' = g u` is the Euler equation of the quadratic functional
`∫ (f u'² + g u²) dx`. When is the functional nonnegative for all functions `u` that vanish near the
ends of the interval? For regular coefficients the answer goes back to Legendre and Jacobi: the
solution that vanishes at one end must not vanish inside the interval. This roadmap treats singular
ends, where `f` may vanish or the coefficients may be unbounded. There the right solution to test is
the principal solution, the smallest one near the singular end. For coefficients that behave like
the powers `x^α` and `x^{α−2}` the roadmap also decides whether there are negative functions
concentrated at the singular point. The case `α = 0` is the inverse-square potential, and `α = 2` is
a double zero of the leading coefficient.

A weaker singularity is a simple pole of the potential in `y'' = qy`. There the solutions are
continuous but have a jump in the derivative, and the jump is the minimum of the energy with the
opposite sign.

Layer 1 treats coefficients that are continuous inside the interval. Layer 2 decides positivity near
a singular point of power type, with the critical case, and describes the small and the large
solution. Layer 3 proves the criterion for the whole interval, first for principal solutions in
general. Layer 4 treats a simple pole of the potential, defines the jump of the derivative, and
relates it to the energy. In plasma physics Layers 2 and 3 are the criteria of Suydam and Newcomb,
and Layer 4 occurs in the theory of tearing modes.

The nearest roadmaps are RegularSturmLiouvilleProblems, on eigenvalues and oscillation for regular
equations; OperatorTheory/UnboundedOperators, on closed forms and Sturm–Liouville operators;
HardyHilbertAndCarlemanInequalities, on weighted inequalities; and VariationalMethods.

## Conventions

- `energy f g u a b` is `∫ (f u'² + g u²) dx` from `a` to `b`.
- `IsTrial u a b` says that `u` is `C¹` with compact support in the open interval, and
  `IsNonneg f g a b` says that the energy of all such functions is nonnegative.
- `IsJacobi f g v s` says that `v` solves `(f v')' = g v` on `s`. Only `f v'` has to be
  differentiable, so `f` need not be.
- In Layers 2 and 3 a singular endpoint of power type is `0`.
- In Layer 4 the equation is `y'' = q y`, and `IsSolution q y s` says that `y` solves it on `s`. The
  potential has the form `q(x) = c/x + r(x)`.
- `IsOuterSolution q y L₁ L₂ D` describes a solution on `[−L₁, L₂]` without the point `0`, with
  `y(−L₁) = y(L₂) = 0` and `y(0) = 1`, where `L₁, L₂ > 0`. The number `D` is the limit of
  `y'(x) − y'(−x)`. In the theory of tearing modes it is called `Δ'`.

## Layer 1: regular coefficients

### 1.1 The identity of Legendre and Jacobi, and the Wronskian

- **Completing the square** (`energy_eq_integral_sq_add`): for `f > 0` and `u`, `w` of class `C¹` on
  `[a, b]`, the energy of `u` is the integral of `f (u' − (w/f)u)² + (g − w' − w²/f)u²` plus the
  difference of `wu²` at the ends.
- **Constancy of the Wronskian** (`exists_wronskian_eq`): for two solutions `u` and `v` on an open
  interval the function `f(uv' − u'v)` is constant.
- **Consequence** (prose): if `w' + w²/f ≤ g` in the open interval, the functional is nonnegative.

*Proof route.* Expand the square and use `(wu²)' = w'u² + 2wuu'`. In the second target only `fu'`
and `fv'` are differentiable, so write the function as `u(fv') − (fu')v`.

*Needs:* Mathlib `intervalIntegral.integral_eq_sub_of_hasDerivAt`.

**Checks.**
- `f = 1`, `g = −1` and `w = −tan x` on an interval inside `(−π/2, π/2)`: `w' + w² = −1`, and the
  energy is the integral of `(u' + u tan x)²` plus boundary terms.
- `w = 0`: the identity is trivial, and the consequence is the case `g ≥ 0`.
- `f = 1`, `g = −1` on `(0, 4)`: `u = sin(πx/4)` has the energy `2(π²/16 − 1) < 0`, so there is no
  `w` with `w' + w² ≤ −1` on this interval.

### 1.2 Jacobi's criterion

- **Criterion** (`isNonneg_iff_ne_zero`): let `f > 0` and `g` be continuous on `[a, b)`, and let `v`
  be the solution with `v(a) = 0` and `(fv')(a) = 1`. The functional is nonnegative on `(a, b)` if
  and only if `v` has no zero in `(a, b)`.

There is no condition at `b`. The criterion is in Giaquinta–Hildebrandt, Chapter 5, §§2.1 and 2.2:
the theorem on p. 280 and the remark on Hilbert's necessary condition on p. 281, with strict forms
in Theorems 1 and 2, pp. 283–284. See also Van Brunt, §10.4, pp. 232–237.

*Proof route.* If `v > 0`, a support lies in `[a', b']` with `a' > a`, and §1.1 applies with
`w = fv'/v`. If `v(c) = 0` with `c < b`, take `v` on `(a, c)` and zero after `c`. Its energy is
zero. It has a corner at `c`, and a small change there makes the energy negative. Smooth the
function and cut it off near `a`.

*Needs:* §1.1.

**Checks.**
- `f = 1`, `g = −1` on `(0, b)`: `v = sin x`, so the functional is nonnegative if and only if
  `b ≤ π`.
- In this example with `b = π` the solution vanishes at `b`, and the functional is nonnegative. A
  zero at the end is allowed.
- The solution `cos x` has a zero in `(0, π)`. A solution that does not vanish at `a` does not
  decide the question.

### 1.3 Positive solutions

- **Existence of a positive solution** (`isNonneg_iff_exists_jacobi_pos`): let `f > 0` and `g` be
  continuous on the open interval. The functional is nonnegative if and only if there is a solution
  `v > 0` on `(a, b)`.
- **Riccati inequality** (`isNonneg_iff_exists_riccati`): this holds if and only if there is `w` of
  class `C¹` with `w' + w²/f ≤ g`.

There is no condition at either end. RegularSturmLiouvilleProblems has the comparison of zeros for
regular endpoints.

*Proof route.* On each compact subinterval §1.2 gives a positive solution. Normalize these to the
value `1` at a fixed point. Their slopes there are bounded, because a solution with too large a
slope has a zero nearby, and a limit of a subsequence is a nonnegative solution that is not zero, so
it is positive. Then `w = fv'/v` satisfies the Riccati equation. The converse is §1.1.

*Needs:* §§1.1, 1.2; Tau Ceti `Analysis/ODE/Caratheodory`.

**Checks.**
- `f = 1`, `g = −1` on `(0, π)`: `v = sin x` and `w = cot x`.
- `f = 1`, `g = −1/(4x²)` on `(0, b)`: `v = √x`, and the statement is Hardy's inequality on the
  interval.
- `f = 1`, `g = −1` on `(0, 4)`: every solution `sin(x + s)` has a zero in the interval, and the
  functional takes negative values.

## Layer 2: a singular point of power type

In this layer `α` is a real number, `f(x)/x^α → A > 0` and `g(x)/x^{α−2} → −C` for `x → 0` from the
right. The number that decides is `(α − 1)²A − 4C`.

### 2.1 Positivity near the singular point

- **Negative functions at every scale** (`exists_neg_near`): if `4C > (α − 1)²A`, then for each
  `δ > 0` the functional takes negative values on functions with support in `(0, δ)`.
- **Positivity** (`exists_isNonneg_near`): if `4C < (α − 1)²A`, the functional is nonnegative on
  `(0, δ)` for some `δ > 0`.

For `α = 0` this is Hardy's inequality with its sharp constant; OperatorTheory/UnboundedOperators
§4.8 has the inequality for the inverse-square potential on the half-line. For `α = 2` it is
Suydam's criterion in the theory of a plasma column (Freidberg, §11.5.2, pp. 465–470; Goedbloed et
al., (9.110)–(9.112), p. 350).

*Proof route.* For `f = Ax^α` and `g = −Cx^{α−2}`, the substitution `u = x^{(1−α)/2} φ(log x)` gives
`∫ (Aφ'² + ((α − 1)²A/4 − C)φ²)`, in the variable `log x`. If `4C > (α − 1)²A`, take a long and
slowly varying `φ`; the errors from `f` and `g` are small near zero. In the other case use
`f ≥ (A − η)x^α`, `g ≥ −(C + η)x^{α−2}` and the weighted Hardy inequality
`(α − 1)² ∫ x^{α−2}u² ≤ 4 ∫ x^α u'²`, which is trivial for `α = 1`.

*Needs:* Tau Ceti `Analysis/Inequalities/Hardy/Integral`, `MeasureTheory/Integral/Hardy`.

**Checks.**
- `f = x²`, `g = −1/2`: the solution `x^{−1/2} cos(½ log x)` has zeros with the ratio
  `e^{2π} ≈ 535.5`. The negative functions exist, but they extend over a large ratio of scales.
- `f = x²`, `g = −3/16`: the solutions are `x^{−1/4}` and `x^{−3/4}`, both positive.
- `f = 1`, `g = −C/x²`: the threshold is `C = 1/4`.
- `f = x`, `g = −C/x`: the threshold is `C = 0`, and `cos(√C log x)` solves the equation for
  `C > 0`.

### 2.2 The critical case

- **Positivity for `4C = (α − 1)²A`** (`exists_isNonneg_near_of_critical`): if `f ≥ Ax^α − Mx^{α+σ}`
  and `g ≥ −((α − 1)²A/4)x^{α−2} − Mx^{α−2+σ}` near zero, for some `σ > 0`, then the functional is
  nonnegative on `(0, δ)` for some `δ > 0`.

*Proof route.* With `u = x^{(1−α)/2}φ(x)` the main part of the energy is `A ∫ xφ'² dx`. The errors
are at most a constant times `∫ x^σ (xφ'² + φ²/x) dx`. For `φ` with support in `(0, δ)`,
`∫ x^{σ−1}φ² dx ≤ (4/σ²) ∫ x^{σ+1}φ'² dx`, so the errors are at most a multiple of `δ^σ ∫ xφ'² dx`.

*Needs:* §2.1; Tau Ceti `MeasureTheory/Integral/Hardy`.

**Checks.**
- `f = x²`, `g = −1/4`: `v = x^{−1/2}` is a positive solution on `(0, ∞)`.
- `f = x²`, `g = −1/4 − k/(log x)²` with `k > 1/4`: with `u = x^{−1/2}φ(log x)` the equation is
  `φ'' = −kφ/(log x)²`, whose solutions oscillate. The errors tend to zero, but not like a power of
  `x`, and the conclusion fails.
- `f = x`, `g = −k` with a constant `k`: here `α = 1`, `C = 0` and `σ = 1`, and there is no
  condition on `k` near zero. These are radial functions in the plane.

### 2.3 Small and large solutions

The exponents are the roots `p₁ > p₂` of `p² + (α − 1)p + C/A = 0`, for `4C < (α − 1)²A`. A solution
is called *small* if `x^{α−2}v²` is integrable near zero.

- **The small solution** (`exists_small_solution`): if `4C < (α − 1)²A` and `f > 0`, there is a
  small solution on `(0, b)` that is not zero, and every small solution is a multiple of it.
- **Asymptotic forms** (`exists_small_and_large_solution`): if moreover `f = Ax^α + O(x^{α+σ})` and
  `g = −Cx^{α−2} + O(x^{α−2+σ})` with `σ > 0`, there are solutions `v₁ ~ x^{p₁}` and `v₂ ~ x^{p₂}`.

*Proof route.* For the first target let `r = x^{1−α}fv'/v`. It satisfies
`x r' = (1 − α)r + x^{2−α}g − (x^α/f)r²`, which in the variable `log x` tends to an autonomous
equation with the simple equilibria `Ap₁` and `Ap₂`. For `x → 0` exactly one solution tends to
`Ap₁`, and all others lead to `Ap₂`. So `log v/log x` tends to `p₁` or to `p₂`, and
`2p₁ + α − 2 > −1 > 2p₂ + α − 2`. For the second target the equation is, in the variable `log x`, a
system with constant coefficients and an exponentially small perturbation. Solve the integral
equation for each exponent by contraction on a half-line, and continue the solutions to `(0, b)`.

*Needs:* §1.1; Mathlib `ContractingWith.exists_fixedPoint`; Tau Ceti `Analysis/ODE/Caratheodory`.

**Checks.**
- `f = x²`, `g = 0`: `v₁ = 1` and `v₂ = 1/x`.
- `f = x²`, `g = −x²`: `v₁ = sin x / x` and `v₂ = cos x / x`.
- `f = x²`, `g = −1/4`: the solutions are `x^{−1/2}` and `x^{−1/2} log x`. No solution is square
  integrable near zero, and the critical case is excluded.

## Layer 3: singular points and the whole interval

### 3.1 Admissible functions

- **Approximation** (`exists_trial_sub_energy_lt`): let `f ≤ Mx^α` and `|g| ≤ Mx^{α−2}` on `(0, b]`,
  and let `u` be locally absolutely continuous on `(0, b]` with `u(b) = 0` and with `fu'²` and
  `x^{α−2}u²` integrable. Then there are trial functions with support in `(0, b)` whose energies are
  arbitrarily close to that of `u`.

For `α = 2` the condition on `u`, besides the integrability of `fu'²`, is that `u²` is integrable.
So such an endpoint does not impose a boundary condition, and unbounded functions may be used.

*Proof route.* Multiply `u` by a cutoff that rises from `0` to `1` between `η` and `2η`. The error
is at most a constant times `∫ (fu'² + x^{α−2}u²) dx` over `(0, 2η)`, which tends to zero. Near `b`
use a similar cutoff and `u(b) = 0`. On the support of the product `u'` is square integrable, and a
convolution makes it smooth.

*Needs:* Mathlib `ContDiffBump`.

**Checks.**
- `f = x²`, `u = x^{−1/4} − 1` on `(0, 1)`: `fu'² = x^{−1/2}/16` and `u²` are integrable, and `u` is
  not bounded.
- `f = x²`, `u = x^{−3/4}` near zero: `u²` is not integrable, and `fu'²` is not either.
- `f = 1`, `g = −c` and `u = cos(πx/2)` on `(0, 1)`, with `π²/4 < c < π²`: the energy of `u` is
  negative, but the functional is nonnegative on trial functions. Here `α = 0`, and `x^{−2}u²` is
  not integrable.

### 3.2 The criterion for principal solutions

A solution `v` is *principal* at `a` if it has no zero in some interval `(a, d]` with `d < b` and
`∫ dx/(fv²)` over `(a, d)` is infinite.

- **Criterion** (`isNonneg_iff_principal_ne_zero`): let `f > 0` and `g` be continuous on `(a, b)`,
  and let `v` be principal at `a`. The functional is nonnegative on `(a, b)` if and only if `v` has
  no zero in `(a, b)`.
- **Small solutions** (`isNonneg_iff_small_solution_ne_zero`): let `a = 0` and `f ≤ Mx^α` near zero,
  and let `v ≠ 0` be a solution with `x^{α−2}v²` integrable near zero. The functional is nonnegative
  on `(0, b)` if and only if `v` has no zero in `(0, b)`.

There is no condition at `b`. The first target contains §1.2, since a solution with `v(a) = 0` at a
regular endpoint is principal, and it also applies in the critical case, where §2.3 gives no small
solution. The second for `α = 2` is Newcomb's criterion (Freidberg, §11.5.3, pp. 470–475; Goedbloed
et al., §7.5.3).

*Proof route.* If `v` has no zero, use §1.3. Conversely let the functional be nonnegative. By §1.3
there is a solution `w > 0`, and `k = f(v'w − vw')` is constant. If `k = 0`, `v` is a multiple of
`w`. Otherwise `(v/w)' = k/(fw²)`, so `v/w` is strictly monotone, and one may take `v > 0` near `a`.
As `(w/v)' = −k/(fv²)` and `w/v > 0`, the divergence of the integral gives `k > 0`. So `v/w` is
positive near `a` and increasing, and `v` has no zero. For the second target the same argument shows
that `v` has no zero near `0`, and the integral is infinite because
`(∫ dx/x)² ≤ ∫ x^{α−2}v² dx · ∫ dx/(x^α v²)`.

*Needs:* §§1.1, 1.3.

**Checks.**
- `f = x²`, `g = −κ²x²`: `v = sin(κx)/x`, and the functional is nonnegative if and only if `κb ≤ π`.
- In this example the large solution `cos(κx)/x` vanishes at `π/(2κ)`. A solution that is not
  principal gives a wrong answer.
- The critical case `f = x²`, `g = −1/4 − x²`: `v = x^{−1/2}J₀(x)` is principal and not square
  integrable, and the functional is nonnegative if and only if `b ≤ 2.4048…`, the first zero of
  `J₀`.
- `g ≥ 0`: a principal solution has no zero, and the functional is nonnegative.
- `f = 1`, `g = −1` on `(0, π)` and `v = cos x`: the integral over `(0, π/2)` is infinite, but it
  diverges at `π/2`, where `v = 0`. So `v` is not principal at `0`, and its zero does not decide the
  question. The condition `v(d) ≠ 0` is needed.

### 3.3 Singular points inside the interval

- **Separation** (`isNonneg_iff_left_and_right`): let `f` and `g` be continuous on `(a, b)`, with
  `0 ≤ f ≤ M|x − c|` for a point `c` inside. The functional is nonnegative on `(a, b)` if and only
  if it is on `(a, c)` and on `(c, b)`.

So with finitely many zeros of `f` of this kind, the intervals between them are tested one by one
with §3.2. On an interval with two singular ends it is enough to test the principal solution of one
end.

*Proof route.* A trial function `u` on `(a, b)` is bounded. Multiply it by a function that is `0`
for `|x − c| ≤ η²`, `1` for `|x − c| ≥ η` and linear in `log |x − c|` between. The change of the
energy is `O(1/log(1/η))`. Then smooth the product.

*Needs:* §3.1.

**Checks.**
- `f = x²` and `g ≥ −1/4` on `(−1, 1)`: the functional is nonnegative on both halves, so on the
  interval.
- `f = 1`, `g = −c` on `(−1, 1)`: on each half the functional is nonnegative for `c ≤ π²`, but on
  the whole interval only for `c ≤ π²/4`. The zero of `f` separates the two sides.
- `f = |x|^β` with `0 ≤ β < 1`: a function with `u(0) = 1` and `u(1) = 0` has `∫₀¹ fu'² ≥ 1 − β`, so
  a cutoff near `0` costs a fixed amount of energy. The bound `M|x − c|` cannot be replaced by
  `M|x − c|^β`.

## Layer 4: a simple pole of the potential

### 4.1 Solutions near the pole

- **Limits** (`exists_tendsto_sub_log`): let `q = c/x + r` on `(0, b)` with `r` integrable. For
  every solution of `y'' = qy` the limits `y₀ = lim y` and `y₁ = lim (y' − c y₀ log x)` exist for
  `x → 0`.
- **Data at the pole** (`exists_solution_of_data`): if `r` is also continuous on `(0, b)`, there is
  exactly one solution for each pair `(y₀, y₁)`.

So `y'` has a limit if and only if `c y₀ = 0`. The logarithm is described in Biskamp, (4.17)–(4.19),
p. 86.

*Proof route.* Let `z = y' − c y log x`. Then `y' = z + c (log x) y` and
`z' = (r − c² (log x)²) y − c (log x) z`, a linear system with integrable coefficients. Its
solutions have limits at zero and are determined by them. The limit of `y' − c y₀ log x` is that of
`z`, since `y − y₀ = O(x |log x|)`.

*Needs:* Tau Ceti `Analysis/ODE/Caratheodory`.

**Checks.**
- `y'' = y/x`: the solution `2√x K₁(2√x)` has `y₀ = 1` and `y₁ = 2γ ≈ 1.15443`. The values of
  `y' − log x` at `10⁻²`, `10⁻⁴` and `10⁻⁶` are `1.09976`, `1.15343` and `1.15442`.
- The solution `√x I₁(2√x) = x + x²/2 + …` has `y₀ = 0` and `y₁ = 1`, without a logarithm.
- `y'' = 2y/x²`: the solutions are `x²` and `1/x`, and the second has no limit. A double pole is
  excluded.

### 4.2 The jump of the derivative

- **Existence of the jump** (`exists_isOuterSolution`): let `q = c/x + r` on both sides of `0`, with
  `r` continuous on `[−L₁, L₂]`. If on each side the only solution that vanishes at `0` and at the
  end is zero, there is an outer solution `y` with a number `D`.
- **Uniqueness** (prose): `y` and `D` are then unique.

The coefficient `c` is the same on both sides, so the logarithms cancel in `y'(x) − y'(−x)`, while
the one-sided derivatives do not exist if `c ≠ 0` (Biskamp, pp. 86–88).

*Proof route.* On each side combine the solutions with the data `(1, 0)` and `(0, 1)` of §4.1, so
that the result vanishes at the end. The logarithms are `c log |x|` on both sides.

*Needs:* §4.1.

**Checks.**
- `q = 0`: `y = 1 − x/L₂` for `x > 0` and `1 + x/L₁` for `x < 0`, and `D = −1/L₁ − 1/L₂`.
- `q = 1/x` and `L₁ = L₂ = 1`: `D ≈ −0.7589`.
- `q = −π²/L²` and `L₁ = L₂ = L`: `sin(πx/L)` vanishes at both ends of `(0, L)`, a solution with
  `y(0) = 1` has `y(L) = −1`, and there is no outer solution.

### 4.3 The jump and the energy

`outerEnergy q u L₁ L₂ δ` is the integral of `u'² + qu²` over the parts of `[−L₁, L₂]` with
`|x| > δ`.

- **Energy of the outer solution** (`tendsto_outerEnergy`): it tends to `−D` for `δ → 0`.
- **Minimum** (`exists_neg_jump_le_outerEnergy`): let the functional be nonnegative on `(−L₁, 0)`
  and on `(0, L₂)`. For each absolutely continuous `u` with `u' ∈ L²`, `u(0) = 1` and
  `u(−L₁) = u(L₂) = 0` the energy has a limit for `δ → 0`, and it is at least `−D`.

The function `y` belongs to this class, so `−D` is the minimum, and it is attained. So `D > 0` is
equivalent to the existence of a function with negative energy that does not vanish at the singular
point, when functions that vanish there have nonnegative energy. For a tearing mode this is the
condition for instability (Biskamp, pp. 86–87, and (4.30), p. 89).

*Proof route.* Integrate by parts outside `(−δ, δ)`. The boundary terms are
`−y'(δ)y(δ) + y'(−δ)y(−δ)`, and `y(±δ) − 1 = O(δ |log δ|)`. For the minimum note that
`u − 1 = O(√|x|)`, so that `(u² − 1)/x` is integrable, and the terms `c/x` cancel. Expand the energy
of `u = y + (u − y)`. The mixed terms are boundary terms that tend to zero, and the energy of
`u − y` is nonnegative on each side by §3.1 with `α = 0`. That target needs `x^{−2}(u − y)²` to be
integrable, which is Hardy's inequality, since `u − y` vanishes at zero and `u' − y' ∈ L²`.

*Needs:* §§3.1, 4.1, 4.2; Tau Ceti `Analysis/Inequalities/Hardy/Integral`.


**Checks.**
- `q = 0` and `L₁ = L₂ = 1`: `−D = 2`, and `u = 1 − x²` has the energy `8/3`.
- `q = k² − 2/cosh² x`, as a limit for `L₁, L₂ → ∞`: `y = e^{−k|x|}(1 + tanh|x|/k)` and
  `D = 2(1/k − k)`, which is `3`, `0` and `−3` for `k = 1/2`, `1` and `2` (Biskamp, (4.22) and
  (4.23), p. 87).
- `q = 1/x` and `L₁ = L₂ = 1`: `−outerEnergy` is `−0.5841`, `−0.7010` and `−0.7469` for `δ = 10⁻²`,
  `10⁻³` and `10⁻⁴`, and converges like `δ (log δ)²` to `D ≈ −0.7589`.
- The unrestricted integral of `qu²` does not converge absolutely if `c ≠ 0`. The symmetric limit is
  part of the statement.

### 4.4 Dependence on a parameter

- **Derivative of the jump** (`hasDerivAt_jump`): if there are outer solutions for the potentials
  `q + l` for all `l` near `κ`, then `dD/dκ = −∫ y² dx`.
- **Monotonicity** (prose): `D` decreases strictly with `κ`, so on an interval of values `κ` for
  which there are outer solutions there is at most one with `D = 0`.

*Proof route.* Multiply the equation for `κ` by the solution for `κ'` and subtract. The integral
over `|x| > δ` leaves `D(κ') − D(κ) = −(κ' − κ) ∫ y_κ y_κ' dx`. A solution on one side that vanishes
at both ends is zero, by its Wronskian with `y`, so the outer solution is unique. The difference of
two solutions for `κ` and `κ'` with the same data at zero solves the system of §4.1 with a small
integrable right side, so it is small. The solution with the data `(0, 1)` is not zero at the end,
so the data of the outer solution are continuous in `κ`.

*Needs:* §§4.1, 4.2; Tau Ceti `Analysis/ODE/Wronskian`, `Analysis/ODE/Caratheodory`.

**Checks.**
- `q = 0` for `L₁, L₂ → ∞`: `D = −2√κ`, with the derivative `−1/√κ`, and `∫ e^{−2√κ|x|} dx = 1/√κ`.
- The second example of §4.3 with `κ = k²`: `dD/dκ = −(1 + k^{−2})/k`, which is `−10`, `−2` and
  `−0.625` for `k = 1/2`, `1` and `2`. A quadrature of `y²` gives `10`, `2` and `0.625`.
- `D` can have a pole as a function of `κ`, where there is no outer solution: for `q = −c` and
  `L₁ = L₂ = 1`, `D = −2√c' cot √c'` with `c' = c − κ`, which has a pole at `c' = π²`. The formula
  for the derivative holds only between poles.

## Downstream consumers

- Stability of a cylindrical plasma: localized modes (§§2.1, 2.2) and modes in the whole column
  (§§3.2, 3.3).
- Tearing modes in a plane or cylindrical current sheet: §§4.1–4.4.
- The second variation in the calculus of variations with one variable: §§1.2, 1.3 and 3.2.
- Radial Schrödinger operators with an inverse-square or a Coulomb potential, after a change of the
  unknown function: §§2.1, 2.3 and 4.1.

## Scope and ownership

This roadmap owns criteria for nonnegativity of one-dimensional quadratic functionals with singular
endpoints, by means of principal solutions, the asymptotic forms of the small and large solutions at
a singular point of power type, and the jump of the derivative at a simple pole of the potential. It
does not own the following.

- Regular eigenvalue problems, Prüfer angles, comparison and oscillation theorems are
  RegularSturmLiouvilleProblems, which excludes singular problems. Layer 1 uses only the solution
  that vanishes at an endpoint.
- Closed forms, form domains, self-adjoint extensions and Weyl's alternative are
  OperatorTheory/UnboundedOperators §§4.7–4.10. The case `α = 0` of §2.1 is, for the exact potential
  on the half-line, equivalent to the inequality in §4.8 there, which is proved there for operators.
- Weighted Hardy inequalities and their constants are HardyHilbertAndCarlemanInequalities. Tau Ceti
  has the cases used here.
- Index forms and conjugate points of geodesics are RiemannianGeometry, and minimization of
  functionals is VariationalMethods.
- The derivation of the functionals from the equations of magnetohydrodynamics is not treated.

## Exact supplier contracts

### From Mathlib

- `ContDiff`, `ContDiffBump`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
  `ContractingWith.exists_fixedPoint`.

### From Tau Ceti

- `Analysis/ODE/Wronskian`: Lagrange's identity for `y'' = qy` (§4.4).
- `Analysis/ODE/Caratheodory`: linear equations with integrable coefficients (§§1.3, 2.3, 4.1, 4.4).
- `Analysis/Inequalities/Hardy/Integral`, `MeasureTheory/Integral/Hardy`: Hardy's inequality for a
  derivative and with a power as weight (§§2.1, 2.2, 4.3).

## Beyond this roadmap

- The accumulation of eigenvalues at zero when `4C > (α − 1)²A`, and the relation of the number of
  zeros to the number of negative eigenvalues.
- Systems of equations, where the solution is replaced by a matrix.
- Boundary terms for a functional with a free end.
- The resistive layer that connects the two sides of the singular point.

## Prior formalization

The Lean project lean-plasma (Braams, Apache 2.0) proves the following without `sorry`. Module names
are relative to `Alpha/Plasma/`.

- `Magnetohydrodynamics/SuydamCriterion`: the first target of §2.1 for `α = 2`.
- `Magnetohydrodynamics/SuydamMarginal`: the target of §2.2 for `α = 2` and `σ = 1`.
- `Reconnection/TearingIndex`: the first target of §4.1, and the limit of `y'(x) − y'(−x)` in §4.2.
- `Reconnection/HarrisTearing`: the second example of §4.3.

## References

- D. Biskamp, *Magnetic Reconnection in Plasmas*, Cambridge University Press, 2000; §4.1.
- J. P. Freidberg, *Ideal MHD*, Cambridge University Press, 2014; §11.5.
- M. Giaquinta and S. Hildebrandt, *Calculus of Variations I*, Springer, 2004; Chapter 5, §2.
- H. Goedbloed, R. Keppens and S. Poedts, *Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas*, Cambridge University Press, 2019; §§7.5.3, 9.4.
- B. van Brunt, *The Calculus of Variations*, Springer, 2004; Chapter 10.
