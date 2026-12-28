# Roadmap: period and action integrals of potential wells

**Summary.** Let `U` be a continuous function on an interval that is first decreasing and then
increasing. It is called a well. The solutions of `x″ = −U′(x)` for which the energy `x′²/2 + U(x)`
has the value `E` oscillate between the two points where `U = E`, with the period
`√2 ∫_{U<E} (E − U)^(−1/2) dx`. The endpoints of the integral move with `E`, and the integrand is
infinite there. This roadmap treats such integrals: their dependence on `E` and on parameters, their
behaviour at the minimum of `U` and at a level that contains a maximum, and the inverse problem of
recovering `U` from the periods. Its main theorems are the following.

- Let `U` be a function on a measure space that is bounded below, with sublevel sets of finite
  measure. For any fixed order `α > 0` the integrals of `(E − U)^(α−1)` over the sets `{U < E}`
  determine the measures of all these sets.
- If `U` is of class `C^(n+1)` near the two points where `U = E`, and these are not critical points,
  the period is of class `C^n` near `E`. It is the derivative of the action, which is the area
  enclosed by the orbit in the phase plane.
- The period of an analytic well with a nondegenerate minimum is an analytic function of the energy
  up to the minimum. At a nondegenerate maximum the period diverges logarithmically, and the
  constant term is given by a convergent integral that is the same for the two sides of the
  separatrix.
- The period as a function of the energy determines the width of the well at each energy, and
  nothing else. In particular it determines an even potential, the only even well with constant
  period is the harmonic one, and there are others that are not even.
- In dimension `d` the integral of `G(φ − |v|²/2)` over the ball `|v|²/2 < φ`, as a function of `φ`,
  is a multiple of the fractional integral of `G` of order `d/2`. So these integrals determine `G`.

FractionalIntegralsAndAbelIntegralEquations supplies the composition law of fractional integrals and
the solution of Abel's equation; the present roadmap carries them to integrals over sublevel sets.
EllipticIntegrals treats the pendulum in closed form, which is the principal example here.
SymplecticGeometry/IntegrableSystems treats radial motion in a central field and action variables
for several degrees of freedom.

Layer 1 treats integrals over sublevel sets in a measure space. Layer 2 treats wells and their
periods and actions at regular energies, and Layer 3 the two kinds of critical energies. Layer 4
solves the inverse problem, using Layers 1 and 2. Layer 5, on integrals over balls, uses only Layer
1.

## Conventions

- **Powers.** `(E − U)^(α−1)` is used only where `U < E`. Integrals over `{U < E}` do not include
  the level set `{U = E}`, which matters for `α = 1`.
- **Wells** (`IsWell`). `I` is an open interval, bounded or not, `x₀ ∈ I`, and `U` is continuous on
  `I`, strictly decreasing to the left of `x₀` and strictly increasing to the right. The *energies
  of the well* (`wellEnergies`) are the numbers `E > U(x₀)` that `U` takes on both sides of `x₀`.
  They form an interval with lower end `U(x₀)`.
- **Turning points.** For an energy `E` of the well, `{x ∈ I : U(x) < E}` is the interval between
  `x₋(E)` and `x₊(E)` (`turningLeft`, `turningRight`). The *width* is `w(E) = x₊(E) − x₋(E)`. The
  equation is `x″ = −U′(x)`, and the *energy* of a solution is the constant value of `x′²/2 + U(x)`.
  An energy of the well is *regular* if `U` is differentiable at both turning points with derivative
  not zero.
- **Period and action.** With integrals over `{x ∈ I : U(x) < E}`, `T(E) = √2 ∫ dx/√(E − U(x))`
  (`wellPeriod`) and `J(E) = 2 ∫ √(2(E − U(x))) dx` (`wellAction`). With a weight `f`,
  `T_f(E) = √2 ∫ f(x) dx/√(E − U(x))` (`wellIntegral`). For `U = kx²/2` the period is `2π/√k` and
  the action is `2πE/√k`. The equation `mx″ = −U′(x)` reduces to the present one by a change of the
  unit of time, which multiplies `T` and `J` by `√m`.
- **Factors.** `T` is the time of a full oscillation, and `J` is a full loop integral. The action
  variable of SymplecticGeometry/IntegrableSystems is `J/(2π)`. The function `semiclassicalAction`
  of TurningPointsAndUniformAiryExpansions §7.1 is `J/(2√2)`.

## Layer 1: integrals over sublevel sets

### 1.1 Level integrals

For a measure `μ` on a measurable space `X`, a measurable `U : X → ℝ` and `α > 0`, the *level
integral* of order `α` is `J_α(E) = Γ(α)⁻¹ ∫_{U < E} (E − U)^(α−1) dμ ∈ [0, ∞]` (`levelIntegral`).

- **Distribution.** `J_α` depends only on the image of `μ` under `U`, and `J_1(E) = μ{U < E}`.
- **Composition** (`lintegral_levelIntegral`). For `α, β > 0` and an s-finite `μ`,
  `Γ(β)⁻¹ ∫_{s < E} (E − s)^(β−1) J_α(s) ds = J_(α+β)(E)`. Route: Tonelli's theorem and the Beta
  integral. For the measure with density `f` on `(a, b)` and `U(x) = x` this is the composition law
  of FractionalIntegralsAndAbelIntegralEquations §1.2 for `f ≥ 0`.
- **Derivative.** If `J_α` and `J_(α+1)` are finite near `E` and `J_α` is continuous at `E`, then
  `J_(α+1)` has the derivative `J_α(E)` at `E`. If only `J_(α+1)` is finite near `E`, it has this
  derivative at almost every point near `E`. If `U` is bounded below, the finiteness of `J_(α+1)`
  follows from that of `J_α`. This is the case `β = 1` of the composition law.

**Checks.**

- For `μ = δ₀ + 2δ₁` on `ℝ` and `U(x) = x`, `J_(1/2)(s) = π^(−1/2)(s^(−1/2) + 2(s − 1)^(−1/2))` for
  `s > 1`, and the law with `α = β = 1/2` gives `J_1(3) = 3`.
- For `U = 0` and `μ(X) = 1`, `J_α(E) = E^(α−1)/Γ(α)` for `E > 0`: for `α < 1` it is infinite in the
  limit `E → 0`, and for `α = 1` it is not continuous at `0`.
- `U(x) = x` for the measure with density `x^(−2)` on `(−∞, −1)`: `J_1(E) = 1/|E|` for `E < −1`, but
  `J_2 = ∞`. The finiteness of `J_(α+1)` is needed in the derivative.
- With `{U ≤ E}` in place of `{U < E}` the statement `J_1(E) = μ{U < E}` is false for the same `U`
  at `E = 0`.

*Needs:* FractionalIntegralsAndAbelIntegralEquations §1.2; Mathlib `MeasureTheory.lintegral`,
`MeasureTheory.Measure.map`, `Complex.betaIntegral`.

### 1.2 Level integrals determine the sublevel sets

- **The theorem** (`measure_sublevel_eq_of_levelIntegral_eq`). Let `U` on `(X, μ)` and `V` on
  `(Y, ν)` be measurable and bounded below, with `μ{U < z}` and `ν{V < z}` finite for `z < E₁`. If
  the level integrals of `U` and `V` of one order `α > 0` agree for almost every `E < E₁`, then
  `μ{U < z} = ν{V < z}` for every `z ≤ E₁`. Route: choose an integer `n > α` and apply §1.1 with
  `β = n − α`, so that the level integrals of order `n` agree below `E₁`. They are finite.
  Differentiate almost everywhere `n − 1` times. The functions `z ↦ μ{U < z}` and `z ↦ ν{V < z}` are
  then equal almost everywhere, and they are monotone and continuous from the left.
- **Formula for order one half.** `μ{U < E} = π^(−1/2) ∫_{s < E} (E − s)^(−1/2) J_(1/2)(s) ds`.
- **Weights.** Let `c` be a lower bound of `U` and `V`, and let `w : ℝ → (0, ∞)` be measurable and
  bounded on `[c, z]` for each `z < E₁`. If the integrals `∫_{U < E} (E − U)^(α−1) w(U) dμ` and
  `∫_{V < E} (E − V)^(α−1) w(V) dν` agree for almost every `E < E₁`, then again
  `μ{U < z} = ν{V < z}` for `z ≤ E₁`. Route: apply the theorem to the measures with densities `w(U)`
  and `w(V)`, and recover the images of `μ` and `ν` by dividing by `w`.

**Checks.**

- `U` itself is not determined: `U(x) = x` and `V(x) = 1 − x` on `(0, 1)` have the same level
  integrals.
- For `α = 3/2` and `w(u) = 1/u` with `U ≥ δ > 0` the integrals are those of `√(E − U)/U`.
- For `w(u) = 1/u`, `u > 0`, the functions `U = x` and `V = 2x` on `(0, 1)` have infinite integrals
  for every `E > 0`, so they agree. The bound on `w` is needed.
- Agreement of the integrals for one `E` is not enough: for `U` constant, the integral at one `E`
  does not separate the value of `U` from the total mass.

*Needs:* §1.1; Mathlib `MeasureTheory.Measure.withDensity`, `Monotone`,
`IntervalIntegrable.ae_hasDerivAt_integral`.

## Layer 2: regular energies

### 2.1 Turning points

- For an energy `E` of the well, `x₋(E) < x₀ < x₊(E)`, `U(x₋(E)) = U(x₊(E)) = E`, and
  `{x ∈ I : U(x) < E}` is the open interval between them.
- `x₊` is continuous and strictly increasing and `x₋` is continuous and strictly decreasing, and
  both tend to `x₀` as `E → U(x₀)`.
- If `U` is of class `C^n`, `n ≥ 1`, and `E` is regular, then `x₋` and `x₊` are of class `C^n` near
  `E`, with derivative `1/U′(x±(E))`. The same holds with "analytic".

**Checks.**

- `U(x) = |x|` on `ℝ`: `x±(E) = ±E`, and every energy is regular although `U` is not differentiable
  at `x₀`.
- `U(x) = x⁴/4`: `x₊(E) = (4E)^(1/4)`, which is not differentiable at `E = 0`.
- `U(x) = 1 − cos x` on `(−π, π)`: the energies of the well are `(0, 2)`, and `E = 2` is not one of
  them.

*Needs:* Mathlib `StrictMonoOn`, `ContDiffAt.toOpenPartialHomeomorph`, `intermediate_value_Icc`.

### 2.2 Dependence on the energy

- **Convergence.** At a regular energy the integral of `|f|/√(E − U)` over the well converges for
  every `f` that is continuous on `I`. Smoothness of `U` and `f` is needed only near the two turning
  points; between them `U` and `f` need only be continuous.
- **Differentiability** (`contDiffAt_wellIntegral`). Let `E` be a regular energy, `U` of class
  `C^(n+1)` and `f` of class `C^n` near `x±(E)`, `n ≥ 0`, and `f` continuous on `I`. Then `T_f` is
  of class `C^n` near `E`. If `U` and `f` are analytic, so is `T_f`. Route: choose `c` close to
  `x₊(E)`, such that `U′ ≠ 0` between `c` and `x₊(E)`. With `g = (f/U′) ∘ x₊`, of class `C^n`, the
  substitution `U(x) = E − (E − U(c))σ²` gives

      ∫_c^{x₊(E)} f/√(E − U) dx = 2√(E − U(c)) ∫_0^1 g(E − (E − U(c))σ²) dσ,

  an integral over a fixed interval with an integrand of class `C^n` in `E`. The same is done at
  `x₋(E)`, and on the interval between the two cuts `E − U` is bounded below.
- **Parameters** (`contDiffAt_wellIntegral_param`). If `U_s(x)` is of class `C^(n+1)` and `f_s(x)`
  of class `C^n` in `(s, x)`, and `U_s` is a well on `I` for each `s`, then `T_f` is of class `C^n`
  in `(E, s)` near a regular energy. The route is the same.

**Checks.**

- For `U = x⁴/4`: `T(E) = 4√π Γ(5/4)/Γ(3/4) · E^(−1/4) ≈ 5.244115 E^(−1/4)`.
- For `U = |x|`: `T(E) = 4√2 · E^(1/2)`, which is smooth for `E > 0` although `U` is not
  differentiable at the bottom.
- At an energy that is not regular the integral may diverge: let `U = 1 + (x − 1)³` for `x ≥ 0` and
  `U = −x` for `x < 0`. At `E = 1` the integrand is `(1 − x)^(−3/2)` near the right turning point.
- Differentiation under the integral sign with fixed `x` is not possible: `(E − U)^(−3/2)` is not
  integrable at a simple turning point.

*Needs:* §2.1; Mathlib `ContDiffAt`, `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`,
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`.

### 2.3 The action

- **Area.** `J(E)` is the Lebesgue measure of `{(x, p) : x ∈ I, p²/2 + U(x) < E}`.
- **Derivative in the energy** (`hasDerivAt_wellAction`). At a regular energy, with `U` of class
  `C¹` near the turning points, `J′(E) = T(E)`. For every energy of a well,
  `J(E) = ∫_{U(x₀)}^E T(s) ds`. Route: §1.1 with `α = 1/2`, `β = 1`, and the continuity of `T` from
  §2.2.
- **Derivative in a parameter** (`hasDerivAt_wellAction_param`). Let `U_s(x)` be of class `C¹` in
  `(s, x)`, a well on `I` for each `s`, with bottom depending on `s`. At a regular energy,
  `∂J/∂s = −T_f(E)` with `f = ∂U_s/∂s`. Route: with `√y = 0` for `y < 0`, the inequality
  `|√y − √x| ≤ |y − x|/√|x|` bounds the difference quotients at the base point `s` by a multiple of
  `|E − U_s|^(−1/2)`, which is integrable on a neighbourhood of the closed well. The integrand has
  no derivative in the parameter when a turning point passes through `x`, so a theorem that compares
  only with the base point is needed.
- **Averages.** By §2.2 with `n = 0` both partial derivatives of `J` are continuous, so `J` is of
  class `C¹` in `(E, s)`. As `∂J/∂E = T > 0`, the equation `J(E(s), s) = J₀` defines a function
  `E(s)` of class `C¹`. One has `∂J/∂s = −T(E)⟨∂U/∂s⟩`, where `⟨f⟩ = T_f/T` is the time average of
  `f` over an oscillation, and so `E′(s) = ⟨∂U/∂s⟩`.

**Checks.**

- `U = kx²/2`: `J = 2πE/√k`, `∂J/∂k = −πE k^(−3/2)`, and `⟨x²/2⟩ = E/(2k)`.
- `U = x²/2 + 0.3x³ + 0.2x⁴`, `E = 0.4`: the difference quotient of `J` and the integral `T` are
  both `5.764135`.
- For the same well and `∂U/∂s = x²/2`, both sides of the second formula are `−1.125283`.

*Needs:* §§1.1, 2.1 and 2.2; Mathlib `MeasureTheory.Measure.prod_apply`,
`hasFDerivAt_integral_of_dominated_loc_of_lip'`.

### 2.4 The motion

- **Period** (`isLeast_period`). Let `U` be a `C¹` well, `E` a regular energy, and `x : ℝ → I` a
  solution of `x″ = −U′(x)` of energy `E`. Then `x` is periodic with least period `T(E)`, and its
  range is `[x₋(E), x₊(E)]`. Only continuity of `U′` is assumed. Route: between turning points
  `x′ = ±√(2(E − U(x)))`, and the time of passage is `T(E)/2`. At a turning point `x″ ≠ 0`, so the
  solution turns at once.
- **Uniqueness.** Two solutions of energy `E` differ by a translation of time.
- **Time averages.** The mean of `f(x(t))` over a period is `T_f(E)/T(E)` for continuous `f`.

For radial motion in a central field the corresponding statements are proved in Tau Ceti, with the
period `TauCeti.radialPeriod`.

**Checks.**

- `x(t) = a cos(ωt)` with `U = ω²x²/2`: least period `2π/ω`, independent of `a`.
- The energy must be regular: in the well `U = 1 + (x − 1)³` for `x ≥ 0`, `U = −x` for `x < 0` of
  §2.2, `x = 1` is a constant solution of energy `1`, which has no least period.
- The number `T(E)/2` is the time between turning points and not a period.

*Needs:* §§2.1 and 2.2; Tau Ceti `Geometry/Symplectic/Hamiltonian/CentralForce/Oscillation`; Mathlib
`Function.Periodic`.

## Layer 3: critical energies

### 3.1 The bottom of the well

Let `U` be twice continuously differentiable near `x₀` with `k = U″(x₀) > 0`.

- **Small oscillations** (`tendsto_wellPeriod_bottom`). `T(E) → 2π/√k` as `E → U(x₀)`, and
  `T_f(E)/T(E) → f(x₀)` for `f` continuous near `x₀`.
- **Quadratic coordinate.** If `U` is analytic near `x₀`, there is an analytic function `X` near `0`
  with `X(0) = x₀`, `X′(0) > 0` and `U(X(z)) = U(x₀) + z²`. So `x±(E) = X(±√(E − U(x₀)))`. Route:
  `U(x) − U(x₀) = (x − x₀)²h(x)` with `h` analytic and `h(x₀) = k/2`; invert `(x − x₀)√(h(x))`.
- **Analyticity** (`exists_analyticAt_wellPeriod`). If `U` is analytic near `x₀`, then `T` is, near
  `U(x₀)`, the restriction of an analytic function. Route: with `e = E − U(x₀)`,
  `T(E) = √2 ∫_{−π/2}^{π/2} X′(√e sin t) dt`, and only the even powers in the series of `X′`
  contribute.
- **The first correction.** If `U` is of class `C⁴` near `x₀`, then
  `T(E) = (2π/√k)(1 + (5U₃² − 3U₂U₄)/(24U₂³) · e + o(e))`, where `U_j` is the derivative of order
  `j` at `x₀`.

**Checks.**

- Pendulum, `U = 1 − cos x`: the coefficient is `1/8`. With `e ≈ θ²/2` for the amplitude `θ` this is
  the familiar `1 + θ²/16`.
- `U = x²/2 + 0.3x³ + 0.2x⁴`: the coefficient is `0.075`; from `T(E)` at `e = 10^(−3)` one finds
  `0.07355`.
- Nondegeneracy is needed: for `U = x⁴/4`, `T(E) → ∞` as `E → 0` by §2.2.
- `J` is analytic at the bottom, but the turning points are not: they are functions of `√e`.

*Needs:* §§2.1, 2.2 and 2.3; Mathlib `AnalyticAt`, `HasStrictFDerivAt.toOpenPartialHomeomorph`.

### 3.2 The logarithm at a nondegenerate maximum

Let `V` be of class `C³` on `[0, L]` with `V(0) = V′(0) = 0`, `V″(0) = k > 0`, and `V > 0` on
`(0, L]`. Put `C = (2k)^(−1/2) log(2kL²) + ∫_0^L (V(y)^(−1/2) − (2/k)^(1/2)/y) dy`. The integral
converges.

- **Both sides** (`tendsto_integral_inv_sqrt_add_log`). As `ε → 0+`,
  `∫_{V > ε} (V − ε)^(−1/2) dy = (2k)^(−1/2) log(1/ε) + C + o(1)` and
  `∫_0^L (V + ε)^(−1/2) dy = (2k)^(−1/2) log(1/ε) + C + o(1)`. Route: compare with `V = ky²/2`, for
  which the integrals are `(2/k)^(1/2) arcosh(L√(k/(2ε)))` and `(2/k)^(1/2) arsinh(L√(k/(2ε)))`. The
  substitution `V = ku²/2`, of class `C²` in `y`, reduces the difference to an integral with a
  bounded factor.
- **The leading term.** If `V` is only of class `C²`, both integrals divided by `log(1/ε)` tend to
  `(2k)^(−1/2)`.
- **Divergence of the period.** Let `U` be of class `C³` up to the ends of the well, let one end be
  a nondegenerate maximum `x₁` of `U` with `U″(x₁) = −κ` and `U(x₁) = E₁`, and let `U` take the
  value `E₁` at the other end with derivative not zero. Then
  `T(E) = κ^(−1/2) log(1/(E₁ − E)) + O(1)`. If both ends are nondegenerate maxima of height `E₁`,
  the coefficient is the sum of the two values `κ^(−1/2)`.
- **Averages.** In the first case `T_f(E)/T(E) → f(x₁)` for continuous `f`. In the second case the
  limit is the mean of the two values with weights `κ^(−1/2)`.

**Checks.**

- `C` depends on `L`, with `dC/dL = V(L)^(−1/2)`, as do the two integrals in the limit `ε → 0`. For
  `V = ky²/2` the integral in `C` vanishes.
- `V = 1 − cos y`, `L = 2`: `C = 1.595637`. At `ε = 10^(−4)` the two integrals plus `2^(−1/2) log ε`
  are `1.595707` and `1.595566`.
- Pendulum: `T(2 − ε) = 2 log(32/ε) + o(1)`, in agreement with `4K(√(1 − ε/2))` and
  `K = log(4/√(1 − k²)) + o(1)` of EllipticIntegrals §3.1. At `ε = 10^(−6)` the values are
  `34.562493` and `34.562497`.
- A maximum with one-sided derivatives that are not zero, as for `−|x|`, gives a finite period.

*Needs:* §2.2; EllipticIntegrals §3.1; Mathlib `Real.arsinh`,
`MeasureTheory.tendsto_integral_filter_of_dominated_convergence`.

### 3.3 Degenerate extrema

- **The power law** (`tendsto_integral_inv_sqrt_degenerate`). Let `p > 2` and `c > 0`, and let `V`
  be of class `C¹` on `[0, L]` with `V(0) = 0`, `V > 0` on `(0, L]` and `V′(y)/y^(p−1) → cp` as
  `y → 0`. Then `ε^(1/2−1/p) ∫_{V > ε} (V − ε)^(−1/2) dy` tends to
  `c^(−1/p) √π Γ(1/2 − 1/p)/(p Γ(1 − 1/p))`. Route: `y = (ε/c)^(1/p) u` and dominated convergence;
  the limit is `c^(−1/p) ∫_1^∞ (u^p − 1)^(−1/2) du`.
- **The bottom.** If `U(x) − U(x₀)` is `c|x − x₀|^p` to leading order with its derivative, `p > 0`,
  then `T(E)e^(1/2−1/p)` tends to `2√(2π) c^(−1/p) Γ(1 + 1/p)/Γ(1/2 + 1/p)` as `e = E − U(x₀) → 0`.

**Checks.**

- `p = 4`, `c = 3`: the limit is `0.996166`. `p = 3`, `c = 1`: it is `2.428651`.
- As `p → 2` the constant tends to infinity, as the logarithm of §3.2 requires.
- The second formula at `p = 2`, `c = k/2` gives `2π/√k`, and at `p = 4`, `c = 1/4` it gives the
  constant `5.244115` of §2.2.

*Needs:* §§2.2 and 3.2; Mathlib `Real.Gamma`, `Complex.betaIntegral`.

## Layer 4: the inverse problem

### 4.1 The width of the well

- **The formula** (`turningRight_sub_turningLeft`). For every well and every energy `E` of it,
  `w(E) = (π√2)⁻¹ ∫_{U(x₀)}^E T(s)/√(E − s) ds`. No differentiability is assumed; the integral
  defining `T(s)` is finite for almost every `s`. Route: §1.2 for Lebesgue measure on `I`, since
  `T = √(2π) · J_(1/2)`.

The formula is in Landau–Lifshitz, §12, pp. 27–29, with the conclusion for even potentials.

**Checks.**

- `T = 2π/√k` constant gives `w(E) = 2√(2E/k)` for `U(x₀) = 0`, the width of the parabola.
- `U = x²/2 + 0.3x³ + 0.2x⁴` at `E = 0.4`: the width and the integral are both `1.702873`.
- The value `U(x₀)` is part of the data: the formula with a smaller lower limit requires `T = 0`
  below the bottom.

*Needs:* §§1.2 and 2.1.

### 4.2 Wells with the same periods

- **The theorem** (`wellPeriod_eq_iff_width_eq`). Two wells with the same value at the bottom have
  the same period for all energies in `(U(x₀), E₁)` if and only if they have the same width for all
  these energies.
- **Even potentials.** If two even wells on symmetric intervals have the same bottom and the same
  periods below `E₁`, they are equal where they are less than `E₁`.
- **The freedom.** Let `U` be a well, let all numbers in `(U(x₀), E₁)` be energies of it, and let
  `s` be a continuous function on `[U(x₀), E₁)` such that `x₊ + s` is strictly increasing and
  `x₋ + s` strictly decreasing. The well with these turning points has the same periods as `U`.

**Checks.**

- `U(x)` and `U(−x)` have the same periods.
- The well with turning points `±√E + √E/2` consists of two half parabolas, `4x²/9` for `x > 0` and
  `4x²` for `x < 0`, and has the periods of `x²`.
- The value at the bottom must be prescribed: `x²` and `x² + 1` have the same constant period for
  all energies above `1`, but the widths `2√E` and `2√(E − 1)`.

*Needs:* §§1.2, 2.1 and 4.1.

### 4.3 Isochronous wells

- **Characterization** (`wellPeriod_const_iff`). The period is `T` for all energies in `(U(x₀), E₁)`
  if and only if `w(E) = (T/π)√(2(E − U(x₀)))` for these energies.
- **Even wells.** An even well with constant period `T` is `U(0) + 2π²x²/T²`.
- **A well that is not even.** On `(−1, ∞)` the function `(ω²/8)(x + 1 − 1/(x + 1))²` is a well with
  bottom `0` and constant period `2π/ω`.
- **The tautochrone.** Let `s` be continuous and strictly increasing on `[0, H)` with `s(0) = 0`,
  and let `g > 0`. The Stieltjes integral `∫_0^h (2g(h − y))^(−1/2) ds(y)` has the value `τ` for
  every `h ∈ (0, H)` if and only if `s(y) = (2τ/π)√(2gy)`. The integral is the time of descent from
  the height `h` along a curve with the arc length `s(y)`, and the solution is the arc of a cycloid.
  This is Abel's problem; see Gorenflo–Kilbas–Mainardi–Rogosin §7.4, p. 187. Route: the integral is
  `T/4` for the even well whose value at `s(y)` is `gy`.

**Checks.**

- For the example that is not even, with `ω = 1`, the turning points at `E = 0.1` are at distance
  `0.894427 = 2√(2E)`, and the period is `2π` at `E = 0.1` and `E = 3`.
- A cycloid of rolling radius `R` has `s² = 8Ry`, so `τ = π√(R/g)`.
- The circle is not a tautochrone: `T` for the pendulum is not constant, by §3.1.

*Needs:* §§4.1 and 4.2.

### 4.4 Wells with prescribed periods

- **Existence** (`exists_even_well`). Let `T > 0` be continuous on `(0, E₁)`, let `√s · T(s)` be
  nondecreasing, and let it tend to `0` as `s → 0`. Then there is an even well with bottom value
  `0`, whose energies include `(0, E₁)`, and whose period is `T(s)` for every `s` in `(0, E₁)`.
  Route: `w(E) = (π√2)⁻¹ ∫_0^1 √(Eσ) T(Eσ) (σ(1 − σ))^(−1/2) dσ` is continuous and strictly
  increasing with limit `0` at `0`. Let `U` be the even function with `x₊ = w/2`, and use the
  uniqueness in §1.2 to get the period `T_U = T` almost everywhere. Fatou's lemma gives `T_U ≤ T`
  everywhere. The mean of `T_U` over `[E − δ, E]` is an integral over `{U < E}` with a kernel that
  is at most `2(E − U)^(−1/2)` and tends to `(E − U)^(−1/2)`, up to the factor `√2`, so by dominated
  convergence `T_U(E)` is the limit of the means of `T`, which is `T(E)`.
- **The precise condition.** A measurable `T : (0, E₁) → [0, ∞]` is almost everywhere the period of
  a well with bottom value `0` if and only if `∫_0^E T(s)(E − s)^(−1/2) ds` is finite, continuous
  and strictly increasing in `E`, with limit `0` at `0`.

**Checks.**

- `T(s) = s^(−1/2)`: the integral is `π` for every `E`, and there is no well. Here `√s · T(s)` does
  not tend to `0`.
- `T(s) = s^(−1/4)`: the width is a multiple of `E^(1/4)`, and the well is a multiple of `x⁴`.
- Every positive nondecreasing continuous `T` that is bounded near `0` is the period of a well.

*Needs:* §§1.2, 4.1 and 4.2; Mathlib `Real.volume_Ioo`.

## Layer 5: integrals over balls of functions of `|v|²`

### 5.1 The integral as a fractional integral

For a function `G` on `[0, ψ]` put `r(φ) = ∫_{|v|²/2 < φ} G(φ − |v|²/2) dv`, an integral over a ball
in `ℝ^d`, for `0 < φ ≤ ψ`. In kinetic theory `G(φ − |v|²/2)` is a stationary distribution of
velocities in a potential `−φ`, and `r` is its density as a function of the potential.

- **The formula** (`integral_energy_eq`). For `φ > 0` and `G` continuous on `[0, φ]`,
  `∫ G(φ − |v|²/2) dv = ((2π)^(d/2)/Γ(d/2)) ∫_0^φ (φ − y)^(d/2−1) G(y) dy`, the first integral over
  `|v|²/2 < φ`. So `r` is `(2π)^(d/2)` times the fractional integral of order `d/2` of `G`. It holds
  for measurable `G ≥ 0`.
- **Stationarity.** If `Φ : ℝ^d → ℝ` is differentiable and `x′ = v`, `v′ = ∇Φ(x)`, then
  `Φ(x) − |v|²/2` is constant.

**Checks.**

- `G = 1`: the volume of the ball of radius `√(2φ)`; for `d = 3` it is `(4π/3)(2φ)^(3/2)`.
- `d = 2`: `r(φ) = 2π ∫_0^φ G`, with derivative `2πG(φ)`.
- `G = cos`, `φ = 0.8`: both sides are `2.115299`, `4.507281` and `7.873271` for `d = 1, 2, 3`.

*Needs:* §1.1; FractionalIntegralsAndAbelIntegralEquations §1.1; Mathlib
`MeasureTheory.Measure.toSphere`, `EuclideanSpace.volume_ball`.

### 5.2 The function from its integrals

- **Uniqueness** (`eqOn_of_integral_energy_eq`). If `ψ > 0`, and `G₁` and `G₂` are continuous on
  `[0, ψ]` and have the same integrals `r(φ)` for `0 < φ < ψ`, they are equal.
- **Dimension one.** If `r` is absolutely continuous on `[0, ψ]`, then
  `G(y) = (π√2)⁻¹ (r(0)y^(−1/2) + ∫_0^y r′(s)(y − s)^(−1/2) ds)` almost everywhere. For `r(0) ≠ 0`
  it is unbounded at `y = 0`.
- **Dimension three.** If `r` is of class `C¹` with `r(0) = 0`, then
  `G(y) = (2√2 π²)⁻¹ d/dy ∫_0^y r′(s)(y − s)^(−1/2) ds` almost everywhere, whenever a solution
  integrable on `(0, ψ)` exists.

The case `d = 1` occurs in the construction of Bernstein–Greene–Kruskal waves, Davidson §4.3, pp.
75–76, (90)–(93).

**Checks.**

- *A sinusoidal potential.* The wave with `φ = ψ(1 + cos kx)/2`, a constant distribution outside the
  well and a density that is affine in `φ` leads to `G(ψ) = (2π − (16 − π)k²ψ)/(8π√(2ψ))`. So
  `G ≥ 0` if and only if `k²ψ ≤ 2π/(16 − π) ≈ 0.488644`. At `ψ = 1`, `G(ψ)` is `0.104423` for
  `k² = 0.2` and `−0.040285` for `k² = 0.6`. A positive `r` does not imply a positive `G`.
- `d = 2`: `G = r′/(2π)`, so `r = φ` gives `G = 1/(2π)`, and `r = 1` is not the integral of a
  continuous `G`, since `r(φ) → 0` as `φ → 0`.
- Agreement at one `φ` does not suffice: for `d = 2` it gives only the integral of `G` over
  `(0, φ)`.

*Needs:* §§1.2 and 5.1; FractionalIntegralsAndAbelIntegralEquations §§1.2, 2.1 and 3.1.

## Worked examples

1. **The pendulum.** `U = 1 − cos x`: energies of the well (§2.1), the limit and the first
   correction at the bottom (§3.1), and the logarithm with its constant at the separatrix (§3.2),
   compared with the closed form of EllipticIntegrals §7.7.
2. **Powers.** `U = |x|^p`: the period (§3.3), and the recovery of `U` from it (§§4.1 and 4.2).
3. **Linear dependence on a parameter.** `U = μB` with a fixed well `B` and `μ > 0`: §2.3 gives
   `∂J/∂μ = −T_B`. In plasma physics these are the bounce period and the longitudinal invariant of a
   particle with magnetic moment `μ` in a field of strength `B`.

## Downstream consumers

- SymplecticGeometry/IntegrableSystems §4.2 has the radial period and the apsidal angle at simple
  turning points, to whose energy dependence §2.2 applies with the weights `1` and `r^(−2)`.
- TurningPointsAndUniformAiryExpansions §7.1 approximates energies by values of the action; §2.3
  gives the derivative of the action, hence the spacing of these values.
- Roadmaps on adiabatic invariants and on averaging in one degree of freedom use Layers 2 and 3.

## Scope and ownership

Owned here: level integrals of a function on a measure space, with their composition and
determination theorems; wells on an interval, with turning points, period, action and weighted
averages; their regularity in the energy and in parameters; the asymptotic behaviour at the bottom
and at extrema of any order; the inverse problem for the period; integrals over balls in `ℝ^d` of
functions of `φ − |v|²/2`.

Boundaries with other roadmaps:

- FractionalIntegralsAndAbelIntegralEquations owns the fractional integrals of functions on an
  interval, their composition law (§1.2), injectivity (§2.1), Abel's equation with its explicit
  solution (§3.1) and the Abel transform of radial functions (Layer 7). Layer 1 here concerns the
  image of a measure under a function, and Layer 5 applies those results.
- EllipticIntegrals owns the complete elliptic integrals with their logarithmic singularity (§3.1)
  and the solution of the pendulum equation (§7.7). They enter in Checks.
- SymplecticGeometry/IntegrableSystems owns action–angle coordinates and the periods of tori (Layer
  2) and the motion in a central field, with the convergence of the time and angle integrals (§4.2).
  The potential there is an effective potential on a half-line. The statements here are for general
  wells, and those on dependence on the energy, on critical energies and on the inverse problem have
  no counterpart there.
- BertrandsTheoremAndTheKeplerProblem owns the limit of the apsidal angle for nearly circular orbits
  (§1.1) and Bertrand's theorem (§2.1). The limit in §3.1 for `T_f/T` is the general statement for a
  weight.
- TurningPointsAndUniformAiryExpansions owns `semiclassicalAction` and the quantization rule (Layer
  7).
- AsymptoticExpansions owns Laplace's method, stationary phase and the Morse lemma in integral form
  (§5.8). The analytic coordinate of §3.1 is for one variable.
- PoincareBendixson and PeriodicOrbitsAndThePoincareMap own periodic orbits of general flows.
- FluidMechanicsAndKineticTheoryDictionary owns the equations of kinetic theory, which are not used
  in Layer 5.

Not treated: several degrees of freedom, monotonicity criteria for the period, quantization,
adiabatic invariance, passage through a separatrix, and stability of the inversion under errors in
the data.

## Exact supplier contracts

### From Mathlib

- `MeasureTheory.lintegral`, `MeasureTheory.Measure.map`, `MeasureTheory.Measure.withDensity`,
  `MeasureTheory.Measure.prod_apply`, `MeasureTheory.Measure.toSphere`,
  `EuclideanSpace.volume_ball`.
- `Complex.betaIntegral`, `Real.Gamma`, `Real.arsinh`.
- `IntervalIntegrable.ae_hasDerivAt_integral`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
  `hasFDerivAt_integral_of_dominated_loc_of_lip'`,
  `MeasureTheory.tendsto_integral_filter_of_dominated_convergence`,
  `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`.
- `ContDiffAt.toOpenPartialHomeomorph`, `HasStrictFDerivAt.toOpenPartialHomeomorph`: §§2.1 and 3.1.

### From Tau Ceti

- `Geometry/Symplectic/Hamiltonian/CentralForce/Oscillation`: the period of radial motion, with
  convergence at simple turning points and periodicity of the motion. It is the model of §2.4 and is
  not used in a proof. The definition `TauCeti.radialPeriod` has a mass, which is `1` here.

### From TauCetiRoadmap.FractionalIntegralsAndAbelIntegralEquations

- §1.1: the integral of order `α` on an interval; §1.2: the composition law; §2.1: injectivity;
  §3.1: the solution of Abel's equation for absolutely continuous data (§§1.1, 5.1 and 5.2).

### From TauCetiRoadmap.EllipticIntegrals

- §3.1: the logarithmic singularity of `K` (a Check of §3.2).

## Beyond this roadmap

- Criteria for the period to be monotone in the energy.
- Expansions to all orders at a separatrix.
- The Gelfand–Leray form and integrals over level sets of functions of several variables,
  Arnold–Gusein-Zade–Varchenko, Chapter 7.

## Prior formalization

The Lean project lean-plasma (Braams, Apache 2.0) proves the following without `sorry`. Module names
are relative to `Alpha/`.

- `Mathematics/ForMathlib/AbelTransform`: §1.1 for order one half and functions on an interval, and
  the inversion for continuous functions.
- `Mathematics/ForMathlib/AbelSublevel`: §1.2 for order `3/2`, the weight `1/u`, and continuous
  functions on `ℝ` with finite measures.
- `Mathematics/ForMathlib/InverseSqrtIntegral`: convergence and the derivative of the action for
  simple zeros, and the leading term in §3.2 below the maximum.
- `Mathematics/ForMathlib/AnalyticMaximum`: the quadratic coordinate of §3.1, at a maximum.
- `Plasma/KineticEquation/TrappedParticles` and `Plasma/KineticEquation/SinusoidalWell`: §5.2 for
  `d = 1` and its first Check.

## References

- V. I. Arnold, S. M. Gusein-Zade and A. N. Varchenko, *Singularities of Differentiable Maps, Volume
  2: Monodromy and Asymptotics of Integrals*, Birkhäuser, 2012 reprint.
- R. C. Davidson, *Methods in Nonlinear Plasma Theory*, Academic Press, 1972.
- L. D. Landau and E. M. Lifshitz, *Mechanics*, third edition, Pergamon Press, 1976; §12.
- R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer, 2014.
