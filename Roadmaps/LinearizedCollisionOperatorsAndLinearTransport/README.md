# Roadmap: linearized collision operators and linear transport

**Summary.** The Boltzmann and Landau collision operators of a gas, linearized at a Gaussian
density, are symmetric and nonpositive operators in the Gaussian `L²` of `ℝ^d`. Their kernel is
spanned by `1`, the coordinates and `|v|²`, the collision invariants. This roadmap proves coercivity
on the orthogonal complement of the kernel, with sharp constants where they are known, and
determines the structure of the response of these operators to linear sources, also when a rotation
term is added. It treats the Boltzmann operator for general kernels and the Landau operator for
general weights together, for `d ≥ 2`. Its main theorems are the following.

- For kernels `b(cos θ)` that depend on the angle only, called Maxwell molecules, the linearized
  Boltzmann operator has the spectral gap `½ ∫ (1 − cos²θ) b(cos θ) dσ`, if this number is finite
  and positive, and the linearized Landau operator with weight one has the gap `4(d − 1)`; both
  constants are attained. Kernels that are bounded below for large relative velocities, called hard
  potentials, have a spectral gap as well. For the Landau operator of the Coulomb interaction there
  is no gap, and a weighted inequality takes its place.
- If the radial factor of a Boltzmann kernel is at most the weight of a Landau operator, the
  quadratic form of the first operator is at most a constant times that of the second. The constant
  depends on the dimension and the angular factor, and its dependence on the dimension is sharp.
- Let `A` be a symmetric coercive form and `M` a skew form on a Hilbert space. The response
  operators of `A + M` and `A − M` are adjoint, which is the Onsager–Casimir reciprocity of
  transport coefficients, and the skew part does not raise any diagonal coefficient.
- In `ℝ³` the linear maps of symmetric trace-free matrices that commute with the rotations about an
  axis form a space of dimension five. The space for vectors has dimension three. So the response of
  the linearized operators with a rotation term has eight coefficients, for kernels with a spectral
  gap and finite energy on polynomials. For Maxwell molecules they are computed in closed form; they
  are the viscosities and heat conductivities of a gas in a magnetic field.

The roadmap builds on four others.
[CollisionInvariantsAndHTheorem](../CollisionInvariantsAndHTheorem/README.md) defines the quadratic
forms and the space of functions of finite energy, and determines the kernel.
[FluidMechanicsAndKineticTheoryDictionary](../FluidMechanicsAndKineticTheoryDictionary/README.md)
defines the operators for one species, with their kernels.
[HermiteExpansionsInPolarCoordinates](../HermiteExpansionsInPolarCoordinates/README.md) supplies the
basis of the Gaussian `L²` in which the operators for Maxwell molecules are diagonal, and
[SpecialFunctionsHigherSpheres](../SpecialFunctionsHigherSpheres/README.md) the Funk–Hecke formula,
with which they are diagonalized. [KineticHypocoercivity](../KineticHypocoercivity/README.md), which
proves relaxation of spatially inhomogeneous linear equations from a microscopic spectral gap, is a
natural consumer of the gaps proved here.

Layer 1 treats the linearized operators: the diagonalization and the sharp gaps for Maxwell
molecules, hard and soft potentials, and the self-adjoint operators with their harmonic components.
Layer 2 treats coercive forms with a skew part on a Hilbert space. Layer 3 treats the maps that
commute with rotations, and ends with the response coefficients of the linearized operators with a
rotation term. Layer 2 and the first three sections of Layer 3 are independent of kinetic theory.

## Conventions

- **Space and measure.** `E = ℝ^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure, `d ≥ 2`
  unless stated otherwise. `dσ` is the sphere measure of Lebesgue measure,
  `MeasureTheory.Measure.toSphere`, of total mass `|S^(d−1)|`.
- **Species.** `ι` is a finite index type with numbers `m_i > 0`, called masses. Its elements are
  called species, as they are species of particles in applications. Several species occur in §1.5
  only; the other sections of Layer 1, and §3.4, have one species of unit mass.
- **Collisions.** `z = v − w` is the relative velocity, and `σ ∈ S^(d−1)` is its direction after the
  collision. With `c = (m_i v + m_j w)/(m_i + m_j)`, `v′ = c + (m_j/(m_i + m_j))|z|σ` and
  `w′ = c − (m_i/(m_i + m_j))|z|σ`. For equal masses this is the σ-representation of
  FluidMechanicsAndKineticTheoryDictionary. The deflection angle is given by `cos θ = ⟨z/|z|, σ⟩`.
  Witness: masses `1` and `3`, `v = (1, 0)`, `w = 0`, `σ = (0, 1)` give `v′ = (1/4, 3/4)`,
  `w′ = (1/4, −1/4)`.
- **Maxwellians.** The Maxwellian of particle mass `m`, number density `ρ`, inverse temperature `β`
  and mean velocity `u` is `ρ(mβ/2π)^(d/2) e^(−mβ|v − u|²/2)`. It is `ρ` times the probability
  density `M_{mβ,u}` of HardSphereDynamicsAndKineticLimits §9.1, and for `m = 1` the Maxwellian of
  mass `ρ` of §9.7 there. Densities `f_i` are *common Maxwellians* if `f_i` is almost everywhere
  such a Maxwellian of mass `m_i` and some density `ρ_i > 0`, with `β` and `u` independent of `i`.
- **Kernels.** The Boltzmann kernels are measurable functions `B_ij(r, cos θ) ∈ [0, ∞]`. The Landau
  kernels are `a_ij(z) = α_ij(|z|)(|z|²I − z ⊗ z)` with measurable weights `α_ij ≥ 0`, as in
  FluidMechanicsAndKineticTheoryDictionary §6.4. Coupling constants are part of `B_ij` and `α_ij`.
  In integrands `0 · ∞ = 0`. Sums over pairs run over ordered pairs `(i, j)`. In `d = 3` the Coulomb
  interaction is `α(r) = r^(−3)`.
- **Forms.** The quadratic forms `𝓔` of the linearized operators are those of
  CollisionInvariantsAndHTheorem §4.1. For one species of unit mass with Maxwellian `M` they are,
  for the Boltzmann and the Landau operator,
  `¼ ∫∫∫ B M(v)M(w)(h(v′) + h(w′) − h(v) − h(w))² dσ dw dv` and `½ ∫∫ M(v)M(w)⟨η, a(v − w)η⟩ dw dv`
  with `η = ∇h(v) − ∇h(w)`; the second is defined for weakly differentiable `h`. They have values in
  `[0, ∞]`. `𝓔(h, k)` is the symmetric bilinear form on functions of finite energy. The linearized
  operator itself is nonpositive.
- **Invariants.** The collision invariants of one species are the functions in the span of `1`,
  `v_1`, …, `v_d` and `|v|²`. For several species they are the families of
  CollisionInvariantsAndHTheorem §2.2, and `N` is their space, the kernel of `𝓔` in `⊕_i L²(M_i dv)`
  under the conditions of §4.2 there.

## Layer 1: the linearized collision operators

### 1.1 Maxwell molecules: diagonalization

One species, `m = 1`, `ρ = 1`, `β = 1`, `u = 0`, `M` the Maxwellian. For `n, l ≥ 0` let `𝓗_{n,l}` be
the space of functions `L_n^{(l + d/2 − 1)}(|v|²/2)Y(v)`, with `Y` a homogeneous harmonic polynomial
of degree `l` and `L_n^{(a)}` the Laguerre polynomial, and let `P_l` be the zonal polynomial of
degree `l` on `S^(d−1)`, normalized by `P_l(1) = 1`.

- **The basis** (consumed). `L²(M)` is the orthogonal Hilbert sum of the `𝓗_{n,l}`, and the sum over
  `2n + l = k` is the space of Hermite polynomials of degree `k`
  (HermiteExpansionsInPolarCoordinates §2.2). The Fourier transform `∫ h(v)M(v)e^{−i⟨ξ,v⟩} dv` of
  `h ∈ 𝓗_{n,l}` (§3.2 there) is `e^{−|ξ|²/2}|ξ|^{2n}Y₁(ξ)` with `Y₁` a multiple of `Y`.
- **The Boltzmann operator.** Let `B(r, cos θ) = b(cos θ)` with `∫ b dσ < ∞`. Then the bounded
  operator `L` with `⟨h, Lh⟩ = −𝓔(h, h)` acts on `𝓗_{n,l}` as the number `−λ_{n,l}`,

      λ_{n,l} = ∫ b(cos θ) E_{n,l}(θ) dσ,   k = 2n + l,
      E_{n,l}(θ) = 1 + δ_{n0}δ_{l0} − cos^k(θ/2) P_l(cos(θ/2)) − sin^k(θ/2) P_l(sin(θ/2)).

  Route: with `ξ^± = (ξ ± |ξ|σ)/2`, the Fourier transform of `M_*M`-weighted gain terms is
  `∫ b(⟨ξ/|ξ|, σ⟩) ĝ(ξ^−)f̂(ξ^+) dσ`; since `|ξ^+|² + |ξ^−|² = |ξ|²` the Gaussian factors cancel,
  and the operator becomes `p ↦ ∫ b (p(ξ^+) + p(ξ^−) − p(ξ) − p(0)) dσ` on homogeneous polynomials
  `p = |ξ|^{2n}Y₁`. The vectors `ξ^±` have length `|ξ|cos(θ/2)` and `|ξ|sin(θ/2)` and make the
  angles `θ/2` and `(π − θ)/2` with `ξ`, so the average over the level sets of `cos θ` gives the
  zonal polynomials, by the mean value property of zonal averages, which is the Funk–Hecke formula.
  The method is that of the diagonalization by Fourier transform quoted in Baranger–Mouhot, p. 5;
  the formula in dimension `d` and its proof are given here.
- **The Landau operator.** For `α = 1` the Landau form is diagonal on the `𝓗_{n,l}` with the
  eigenvalues `λ^L_{n,l} = (d − 1)k + l(l + d − 2)` for `k = 2n + l ≥ 3`, `λ^L_{0,2} = 4d`, and `0`
  for `(n, l) = (0, 0), (0, 1), (1, 0)`. Route: on polynomials, the operator is
  `Lh = div(ā∇h) − ⟨v, ā∇h⟩ −` (the term of `∇h(w)`), with `ā(v) = (|v|² + d − 1)I − v ⊗ v`; the
  first part is `(d − 1)(Δ − v·∇) + Δ_S`, with `Δ_S` the Laplacian of the sphere acting on angles,
  which is diagonal with the numbers `(d − 1)k + l(l + d − 2)`; the second part is a polynomial of
  degree at most two in `v`, so it changes only the eigenvalues with `k ≤ 2`.

*Needs:* CollisionInvariantsAndHTheorem §4.1; FluidMechanicsAndKineticTheoryDictionary §§6.1 and
6.4; HermiteExpansionsInPolarCoordinates §§2.2 and 3.2; LaguerreJacobi §1.1;
SpecialFunctionsHigherSpheres §§2.2, 3.1, 3.3 and 4.3; Mathlib `fourierIntegral_gaussian`,
`Polynomial.hermite`.

**Checks.**

- Invariants: `λ_{0,0} = λ_{0,1} = λ_{1,0} = 0`, since `cos² + sin² = 1`.
- `λ_{0,2} = (d/(2(d − 1))) ∫ b sin²θ dσ` and `λ_{1,1} = λ_{2,0} = ½ ∫ b sin²θ dσ`. For `d = 3` and
  `∫ b dσ = 1`, `b` constant, these are `1/2`, `1/3` and `1/3`, and `λ_{0,3} = 3/4`.
- The ratio `λ_{1,1}/λ_{0,2} = (d − 1)/d` is `2/3` for `d = 3` for both operators, `8/12` for
  Landau: this is the Prandtl number `2/3` of a monatomic gas of Maxwell molecules.
- Landau, `d = 3`: `λ^L_{0,2} = 12`, `λ^L_{1,1} = λ^L_{2,0} = 8`, `λ^L_{0,3} = 18`,
  `λ^L_{1,2} = 14`. The general formula would give `10` at `(0, 2)`: the term of `∇h(w)` adds `2`.

### 1.2 Maxwell molecules: the spectral gap

One species of unit mass and density, any `β > 0` and `u`; `h ∈ L²(M)` orthogonal to `1`,
`v_1, …, v_d` and `|v|²` (`IsOrthogonalPerturbation`).

- **Boltzmann** (`boltzmannForm_gap_maxwellMolecules`). For every measurable `b ≥ 0`, with or
  without cutoff, `½ ∫ (1 − ⟨e, σ⟩²)b(⟨e, σ⟩) dσ · ‖h‖² ≤ 𝓔(h, h)`, with `e` any unit vector. The
  constant is finite exactly under the finite momentum-transfer condition of
  FluidMechanicsAndKineticTheoryDictionary §6.3, and it is positive unless `b(⟨e, σ⟩) = 0` for
  almost every `σ`. Equality holds for `h(v) = g(√β(v − u))` with `g ∈ 𝓗_{1,1}` or `g ∈ 𝓗_{2,0}`. If
  the constant is infinite, the inequality says that only `h = 0` has finite energy. Route, with
  cutoff: with `C = cos(θ/2)`, `S = sin(θ/2)`, `1 − C⁴ − S⁴ = ½ sin²θ`, and
  `C^kP_l(C) + S^kP_l(S) ≤ C⁴ + S⁴` for `k ≥ 4` by `P_l ≤ 1`, for `(k, l) = (3, 1)` with equality,
  for `(3, 3)` because `P_3(x) = ((d + 2)x³ − 3x)/(d − 1) ≤ x` on `[0, 1]`, and for `(2, 2)` by the
  value of §1.1. In general truncate `b` and use monotone convergence.
- **Landau** (`landauForm_gap_maxwellMolecules`). For `α = 1`, `4(d − 1)‖h‖² ≤ 𝓔(h, h)` for weakly
  differentiable `h`, with equality for the functions `g(√β(v − u))` of the previous item. Route,
  for `β = 1` and `u = 0`: `𝓔(h, h) = ½ Σ_{a<b} ‖Λ_ab H‖²` in `L²(M ⊗ M)`, with
  `H(v, w) = h(v) + h(w)` and `Λ_ab = z_a D_b − z_b D_a`, `D = ∇_v − ∇_w`. Each `Λ_ab` is skew and
  maps Hermite polynomials of degree `k` on `E × E` to such polynomials, so the form is the sum of
  its values on the components of `h` of each degree, whether or not it is finite; the integration
  by parts against a polynomial uses cutoffs that are functions of `|v|² + |w|²`, which `Λ_ab`
  annihilates. §1.1 gives the values.

*Needs:* §1.1; CollisionInvariantsAndHTheorem §4.1; FluidMechanicsAndKineticTheoryDictionary §6.3;
SpecialFunctionsHigherSpheres §4.1.

**Checks.**

- `d = 3`, `b = 1/(4π)`: the gap is `1/3`. For Landau in `d = 2` and `d = 3` it is `4` and `8`.
- The gap does not depend on `β`: `α = 1` makes `a` quadratic in the velocity, which compensates two
  derivatives.
- For a density `ρ` both constants are multiplied by `ρ`.
- The orthogonality is needed: `h = |v|²` has `𝓔(h, h) = 0`.

### 1.3 Hard potentials

One species, as in §1.2.

- **Boltzmann** (`boltzmannForm_gap_hardPotentials`). Let `B(r, cos θ) = Φ(r)b(cos θ)`, with
  `Φ(r) ≥ c₀ > 0` for `r ≥ R` and `inf_{σ₁,σ₂} ∫ min(b(⟨σ₁, σ⟩), b(⟨σ₂, σ⟩)) dσ ≥ κ > 0`. Then there
  is `c > 0`, depending on `d, β, R, c₀` and `κ` only, with `c‖h‖² ≤ 𝓔(h, h)` for `h` orthogonal to
  the invariants (Baranger–Mouhot, Theorem 1.1, p. 6, with (1.1)–(1.3), p. 3, for `β = 2`; a
  dilation of the velocity gives every `β`). The proof there first replaces `b` by a constant by
  passing through an intermediate direction, where `κ` enters, and then compares with the form for
  `B = 1` by passing through an intermediate collision of large relative velocity; the gap of the
  latter is §1.2.
- **Comparison of the two forms** (`boltzmannForm_le_landauForm`). Let `Φ ≥ 0` and `b ≥ 0` be
  measurable and `Φ ≤ α`. For every weakly differentiable `h`, with `e` any unit vector and
  `θ = arccos ⟨e, σ⟩`, `𝓔_{Φb}(h, h) ≤ (1/(8(d − 1))) ∫ θ² b(cos θ) dσ · 𝓔_α(h, h)`, where `𝓔_{Φb}`
  is the Boltzmann form with the kernel `Φ(r)b(cos θ)` and `𝓔_α` the Landau form with the weight
  `α`. Route: fix the centre of mass `c` and `r = |v − w|`, on which `M(v)M(w)` depends only. Then
  `H(σ) = h(v) + h(w)`, with `v, w = c ± rσ/2`, is a function on the sphere, and
  `|∇H|² = (r²/4)|Π(∇h(v) − ∇h(w))|²`, with `Π` the projection orthogonal to `σ`. For smooth `H`
  integrate along the great circle from `k` to `σ` and average over the unit tangent directions, for
  which the mean of `⟨∇H, τ⟩²` is `|∇H|²/(d − 1)`:
  `∫∫ b(⟨k, σ⟩)(H(σ) − H(k))² dσ dk ≤ (∫ θ²b dσ/(d − 1)) ∫ |∇H|² dk`. The factor `1/8` is `¼` of the
  Boltzmann form, over `½` of the Landau form, times the `¼` in `|∇H|²`. For a weakly differentiable
  `h`, `H` is weakly differentiable on the sphere for almost every `(c, r)`, by Fubini's theorem in
  the coordinates `(c, r, σ)`; if `∇H` is square integrable, the averages of `H ∘ R` over rotations
  `R` near the identity are smooth, their gradients have no larger norm than `∇H`, and Fatou's lemma
  gives the inequality for `H`.
- **Landau** (`landauForm_gap_hardPotentials`). Let `α(r) ≥ c₀ > 0` for `r ≥ R`. Then there is
  `c > 0`, depending on `d, β, R` and `c₀` only, with `c‖h‖² ≤ 𝓔(h, h)` for weakly differentiable
  `h` orthogonal to the invariants (Baranger–Mouhot, Theorem 1.2, p. 7). Route, different from the
  one there: the comparison with `b = 1` and `Φ = c₀1_{r ≥ R}`, and the Boltzmann case.
- These are lower bounds for forms with values in `[0, ∞]`. They do not say that any `h ≠ 0`
  orthogonal to the invariants has finite energy; for that see §1.5.

*Needs:* §1.2; CollisionInvariantsAndHTheorem §4.1; FluidMechanicsAndKineticTheoryDictionary §§6.1
and 6.4; Tau Ceti `TauCeti.HasWeakFDerivOn`.

**Checks.**

- Hard spheres in `d = 3`, `B = r/4` in FluidMechanicsAndKineticTheoryDictionary §6.1, satisfy the
  hypotheses with `b` constant.
- `Φ` may vanish near `r = 0`, but a bound from below only near `r = 0` does not suffice: for the
  Landau form in `d ≥ 3` this is §1.4, and for the Boltzmann form see Baranger–Mouhot, p. 5.
- The infimum condition excludes angular kernels supported near `θ = 0`.
- The inequality between the two forms for `d = 3`, `R = 0` and `c₀ = 1`:
  `∫ θ² dσ = 2π(π² − 4) ≈ 36.88`. On `𝓗_{2,0}` the forms are `4π/3 ≈ 4.19` and `8` times `‖h‖²`, by
  §1.2, and `4.19 ≤ (36.88/16) · 8 ≈ 18.4`.
- The constant `1/(8(d − 1))` cannot be lowered. For `Φ = α = 1` the two sides on `𝓗_{0,2}` are, by
  §1.1, `(d/(2(d − 1))) ∫ b sin²θ dσ` and `(d/(2(d − 1))) ∫ bθ² dσ` times `‖h‖²`, and their ratio
  tends to `1` when `b` concentrates at `θ = 0`.

### 1.4 Soft potentials and Coulomb interactions

One species, as in §1.2; `⟨v⟩ = (1 + |v|²)^(1/2)`, and `h ∈ L²(M)` is orthogonal to the invariants.
Since `𝓔(h, h)` does not change when an invariant is added to `h`, the inequalities apply to
`h − Πh` for every `h ∈ L²(M)`, `Π` the orthogonal projection onto the invariants. They hold for all
such `h`, with values in `[0, ∞]`, and no operator domain occurs in them.

- **Weighted coercivity, Boltzmann** (`boltzmannForm_ge_weighted`). Let `B = Φb` with `Φ(r) ≥ C r^γ`
  for `r > 0`, `C > 0`, `γ ∈ (−d, 1]`, and `b` as in §1.3. Then there is `c > 0`, depending on
  `d, β, u, γ, C` and `κ` only, with `c‖⟨v⟩^{γ/2}h‖² ≤ 𝓔(h, h)`. This is Mouhot, Theorem 1.1, p. 8,
  with (1.1)–(1.3), p. 5, for `β = 2`, `u = 0` and `h` in the domain of the linearized operator; an
  upper bound for `Φ` is assumed there and is not used, as `𝓔` increases with `B`. Route from the
  source to all `h`: as in the proofs there replace `b` by a constant, and `Φ` by a multiple of
  `r^γ` if `γ > 0` and of `min(r^γ, 1)` if `γ < 0`; the case `γ = 0` is §1.3. For `γ < 0` the form
  is then bounded on `L²(M)`, so that every `h` is in the domain. For `γ > 0` replace `r^γ` by
  `min(r, n)^γ`. The form is then `∫ ν_n h² M − ⟨K_n h, h⟩` with bounded operators `K_n` whose norms
  are bounded in `n`, by Grad's estimates of the kernels, and `ν_n ≥ c′ min(⟨v⟩, n)^γ`; with §1.3,
  `∫ ν_n h² M ≤ C′𝓔(h, h)`, and `n → ∞`.
- **Weighted coercivity, Landau** (`landauForm_ge_weighted`). Let `α(r) ≥ C r^γ` for `r > 0`,
  `C > 0` and `γ ∈ [−d, 1]`. Then there is `c > 0`, depending on `d, β, u, γ` and `C` only, with
  `c(‖⟨v⟩^{γ/2}∇h‖² + ‖⟨v⟩^{1+γ/2}h‖²) ≤ 𝓔(h, h)` for weakly differentiable `h`. This is Mouhot,
  Theorem 1.3, p. 10, for `β = 2`, `u = 0` and `h` in the domain of the linearized operator; the
  form core below extends it to all `h`. It holds for the Coulomb interaction, `d = 3`, `γ = −3`,
  with the weight `⟨v⟩^{−1/2}` in the last term.
- **A form core.** Let `α(r) = r^γ`, `γ ∈ [−d, 1]`. Every weakly differentiable `h ∈ L²(M)` with
  `𝓔(h, h) < ∞` is a limit of smooth compactly supported functions in the norm of
  CollisionInvariantsAndHTheorem §4.1. Route: let `ā(v) = ∫ a(v − w)M(w) dw`. By the completeness
  argument there, `∇h` is locally square integrable. Insert `χ(v)²χ(w)²`, `χ = χ_R` a smooth cutoff
  at `|v| = R`, into the integral of `𝓔` and expand the square. Integrate the mixed term by parts in
  `v` and `w`. The derivatives of `a` that occur are bounded by `|z|^{γ+2}`, `|z|^{γ+1}` and
  `(d + γ)|z|^γ`, with a multiple of the delta function in place of the last for `γ = −d`; so the
  mixed term is at most `C‖h‖²`, uniformly in `R`, and `∫ M⟨∇h, ā∇h⟩ ≤ 𝓔(h, h) + C‖h‖²`. Conversely
  `𝓔(h, h) ≤ 2 ∫ M⟨∇h, ā∇h⟩`. The gradient of `χ_R` is radial and the radial eigenvalue of `ā` is at
  most `C⟨v⟩^γ`, so `χ_R h → h` with an error `O(R^{γ−2})‖h‖²` from `∇χ_R`; then mollify.
- **No spectral gap** (`landauForm_no_gap`). For the Landau form with `α(r) = r^γ`, `−d ≤ γ < −2`,
  there is no `c > 0` with `c‖h‖² ≤ 𝓔(h, h)` for all smooth `h` of finite energy orthogonal to the
  invariants. Route, for `u = 0`: for a smooth compactly supported `χ ≠ 0` let
  `h_R(v) = M(v)^{−1/2}χ(v − Re₁)`. Then `‖h_R‖² = ∫ χ²`, the projection of `h_R` on the invariants
  tends to zero, and it does not change the energy. As above,
  `𝓔(h_R, h_R) ≤ 2 ∫ M⟨∇h_R, ā∇h_R⟩`, and `∇h_R = M^{−1/2}(∇χ + (β/2)χv)`. For the matrix `ā(v)` at
  `|v| ≥ 1` split the integral at `|w| = |v|/2`. The far part is exponentially small, since
  `|z|^{γ+2}` is locally integrable. In the near part `|v − w| ≥ |v|/2`, so that
  `|a(v − w)| ≤ C|v|^{γ+2}`, and, with `e = v/|v|`,
  `⟨e, a(v − w)e⟩ = |v − w|^γ(|w|² − ⟨w, e⟩²) ≤ C|v|^γ|w|²`. So the term of `∇χ` contributes
  `O(R^{γ+2})`, and that of `χv` contributes `O(R² · R^γ)`.

*Needs:* §§1.2 and 1.3; CollisionInvariantsAndHTheorem §§4.1 and 4.2;
FluidMechanicsAndKineticTheoryDictionary §§6.1 and 6.4; Tau Ceti `TauCeti.HasWeakFDerivOn`.

**Checks.**

- `d = 3`, Coulomb, `β = 1`: at `|v| = 12` the transverse and radial eigenvalues of
  `∫ a(v − w)M(w) dw` are close to `1/|v|` and `2/|v|³`; so `𝓔(h_R, h_R)` is of order `1/R`.
- For `γ = 0` the weights in the Landau estimate are `1` and `⟨v⟩`, stronger than §1.2 but without
  the sharp constant.
- The range `−d ≤ γ < −2` is empty for `d = 2`; there the Coulomb exponent is `γ = −2`, and the
  Landau form has a spectral gap by the next Check.
- For `γ ≥ −2` the weight `⟨v⟩^{1+γ/2}` is at least `1`, and the estimate contains a spectral gap.

### 1.5 Finite energy, the operators and harmonic components

Let the `M_i` be common Maxwellians, `H = ⊕_i L²(M_i dv)`, and `𝓓` the finite-energy space of
CollisionInvariantsAndHTheorem §4.1, and let the weights of a Landau form satisfy the condition
stated there for completeness.

- **Polynomials have finite energy.** For a unit vector `e` let
  `Λ_ij(r) = ∫ B_ij(r, ⟨e, σ⟩) sin²(θ/2) dσ`, `cos θ = ⟨e, σ⟩`, the half-angle moment of
  FluidMechanicsAndKineticTheoryDictionary §6.1. The *finite-energy condition* is
  `Λ_ij(r) ≤ C(r^(−a) + r^k)` for some `C`, some `k` and some `a < d + 2`, for all `i, j`; for one
  species `∫ B(r, ⟨e, σ⟩)(1 − ⟨e, σ⟩²) dσ` may take the place of `Λ`. For the Landau form it is the
  condition on the weights in CollisionInvariantsAndHTheorem §3.1. Under it every family of `C¹`
  functions whose gradients have polynomial growth has finite energy; so `𝓓` is dense in `H`. Route:
  `|v′ − v|` and `|w′ − w|` are at most `2|z| sin(θ/2)`. For one species also
  `|v′ − w| = |w′ − v| = |z| cos(θ/2)`, so that `|h(v′) + h(w′) − h(v) − h(w)|²` is at most
  `4S²|z|² min(sin²(θ/2), cos²(θ/2)) ≤ 2S²|z|² sin²θ`, `S` the supremum of `|∇h|` on the ball of
  radius `(|v|² + |w|²)^{1/2}`.
- **The operators.** Let `𝓓` be dense. The form `𝓔` on the Hilbert space `𝓓` with its inclusion into
  `H` defines a self-adjoint nonnegative operator `𝓛` (Tau Ceti
  `ContinuousLinearMap.closedFormOperator`): `h` is in its domain, with `𝓛h = g`, if and only if
  `h ∈ 𝓓`, `g ∈ H` and `𝓔(h, k) = ⟨g, k⟩` for every `k ∈ 𝓓`. The linearized collision operator is
  `−𝓛`. An inequality `c‖h‖² ≤ 𝓔(h, h)` on `N^⊥` gives `c‖h‖² ≤ ⟨𝓛h, h⟩` for `h` in the domain of
  `𝓛` orthogonal to `N`.
- **Agreement with the collision operator.** For one species, `m = 1`, and a kernel with
  `∫ B(r, ⟨e, σ⟩) dσ ≤ C(r^(−a) + r^k)`, `a < d`, every bounded measurable `h` is in the domain of
  `𝓛`, and `𝓛h = −M^{−1}(Q(M, Mh) + Q(Mh, M))` with the bilinear operator `Q` of
  FluidMechanicsAndKineticTheoryDictionary §6.1.
- **Harmonic components.** Let all `M_i` have mean velocity `0`, and let `P_l h` be the function
  whose restriction to the sphere of radius `r`, for each species and almost every `r`, is the
  component of `h` of degree `l` in the decomposition of `L²(S^(d−1))` into spherical harmonics.
  Then `P_l` maps `𝓓` into `𝓓`, and for `h, k ∈ 𝓓`, `𝓔(P_l h, k) = 𝓔(h, P_l k)`,
  `𝓔(P_l h, P_{l′} k) = 0` for `l ≠ l′`, and `𝓔(h, h) = Σ_l 𝓔(P_l h, P_l h)`. Density of `𝓓` is not
  assumed. Route: let `G : H → 𝓓` be given by `⟨Gf, k⟩ + 𝓔(Gf, k) = ⟨f, k⟩` for `k ∈ 𝓓`. By the
  symmetry of `𝓔` (CollisionInvariantsAndHTheorem §4.1), `G` commutes with `SO(d)`. If `l ≠ l′` and
  `g` is a family of functions of `|v|`, one for each species, `Y ↦ P_{l′}G(gY)` maps the harmonics
  of degree `l` equivariantly into a sum of copies of those of degree `l′`, which are irreducible
  over `ℝ` and not equivalent to them, so it is zero; hence `P_l G = GP_l`. In the norm of `𝓓`,
  `‖P_l Gf‖² = ⟨P_l f, GP_l f⟩ ≤ Σ_{l′} ⟨P_{l′}f, GP_{l′}f⟩ = ‖Gf‖²`. The range of `G` is dense in
  `𝓓`, so `P_l` extends to a contraction of `𝓓`; it is symmetric and idempotent there, and the
  ranges of the `P_l` span a dense subspace.

*Needs:* CollisionInvariantsAndHTheorem §§3.1, 4.1 and 4.2; FluidMechanicsAndKineticTheoryDictionary
§6.1; SpecialFunctionsHigherSpheres §2.2; Tau Ceti `ContinuousLinearMap.closedFormOperator`,
`InnerProductSpace.formSolutionOperator`.

**Checks.**

- The bound `a < d + 2` is where `∫_{|z| ≤ 1} |z|^{2−a} dz` converges. The Coulomb weight in `d = 3`
  has `a = 3`.
- For Maxwell molecules the finite-energy condition for one species is the finite momentum-transfer
  condition of FluidMechanicsAndKineticTheoryDictionary §6.3, with `a = k = 0`.
- A lower bound for the kernel does not give finite energy: `Φ = 1` and `b = ∞` satisfy the
  hypotheses of §1.3, and by §1.2 no `h ≠ 0` orthogonal to the invariants has finite energy.
- For different masses the moment with `sin²θ` does not suffice: at `θ = π`, `v` and `w` are
  exchanged only if the masses are equal.

## Layer 2: coercive forms with a skew part

`V` is a real Hilbert space, `A` and `M` are bounded bilinear forms on `V`, `A` is symmetric and
coercive (Mathlib `IsCoercive`), and `M` is skew, `M(x, x) = 0`. Then `A + M` is coercive with the
constant of `A`.

### 2.1 The response operator

For a coercive form `B` and `b ∈ V` let `𝓡_B b` be the vector with `B(𝓡_B b, y) = ⟨b, y⟩` for all
`y`. It is Tau Ceti's `IsCoercive.solutionOfInner`, the inverse of Mathlib's Lax–Milgram equivalence
`IsCoercive.continuousLinearEquivOfBilin`; existence and uniqueness are consumed.

- The forms `B^†(x, y) = B(y, x)` (`isCoercive_flip`) and `A + M` (`isCoercive_add`) are coercive
  with the constants of `B` and `A`. The proofs are given in `Suggested.lean`.
- Let `c > 0` and `c‖x‖² ≤ B(x, x)` for all `x`. Then `‖𝓡_B b‖ ≤ ‖b‖/c`, which is Tau Ceti's
  `ContinuousLinearMap.norm_ringInverse_apply_le_of_coercive`, and `⟨b, 𝓡_B b⟩ ≥ c‖𝓡_B b‖²`, which
  is positive for `b ≠ 0`.
- **Dissipation.** For `x = 𝓡_{A+M} b`, `⟨b, x⟩ = A(x, x)`: the skew part does not contribute.
- **Continuity.** `B ↦ 𝓡_B` is continuous on coercive forms, and
  `𝓡_{B₁} − 𝓡_{B₂} = 𝓡_{B₁} (B₂ − B₁) 𝓡_{B₂}` with the forms read as operators.

*Needs:* Mathlib `IsCoercive`, `IsCoercive.continuousLinearEquivOfBilin`; Tau Ceti
`IsCoercive.solutionOfInner`, `ContinuousLinearMap.norm_ringInverse_apply_le_of_coercive`.

**Checks.**

- `V = ℝ²`, `A = λ⟨·, ·⟩`, `M(x, y) = Ω⟨Jx, y⟩`: the response is `(λ − ΩJ)/(λ² + Ω²)`.
- For `λ = 0` and `Ω ≠ 0` the form is not coercive although its operator is invertible.

### 2.2 Reciprocity

- **Reciprocity** (`inner_response_flip`). For a coercive `B` and `B^†(x, y) = B(y, x)`,
  `⟨a, 𝓡_B b⟩ = ⟨b, 𝓡_{B^†} a⟩`. For `B = A + M`, `B^† = A − M`: the coefficients
  `T_ij(M) = ⟨b_i, 𝓡_{A+M} b_j⟩` satisfy the Onsager relation `T_ij(M) = T_ji(−M)`. The proof is
  given in `Suggested.lean`.
- **Parity.** Let `R` be a linear isometric involution of `V` that leaves `A` and `M` invariant, and
  let `R b_i = ε_i b_i` with `ε_i = ±1`. Then `T_ij = ε_i ε_j T_ij`, so coefficients between sources
  of opposite parity vanish.
- **Casimir's relation.** Let `R` leave `A` invariant and `M(Rx, Ry) = −M(x, y)`, with
  `R b_i = ε_i b_i`. Then `T_ij(M) = ε_i ε_j T_ij(−M) = ε_i ε_j T_ji(M)`.

Onsager's principle for the thermal conductivity and the viscosity of a gas is Lifshitz–Pitaevskii
§9, pp. 27–28; in a magnetic field it is their (13.11) and (13.16), §13, pp. 44–45.

*Needs:* §2.1; Mathlib `ContinuousLinearMap.flip`.

**Checks.**

- In §2.1's first Check, `T_12(Ω) = −T_12(−Ω) = T_21(−Ω)`.
- If `M ≠ 0` then `T` is not symmetric in general: `T_12 = Ω/(λ² + Ω²) = −T_21` there.

### 2.3 The effect of the skew part and the variational principle

- **Monotonicity** (`inner_response_add_le`). `⟨b, 𝓡_{A+M} b⟩ ≤ ⟨b, 𝓡_A b⟩`. Route:
  for `x = 𝓡_{A+M} b`, `⟨b, x⟩² ≤ ⟨b, 𝓡_A b⟩ A(x, x)` by the Cauchy–Schwarz
  inequality of `A`, and `A(x, x) = ⟨b, x⟩`. Equality holds if and only if `M(𝓡_A b, ·) = 0`.
- **The maximum principle** (`isGreatest_inner_response`). For `x ∈ V` let `y(x)` be the vector with
  `A(y(x), ·) = M(x, ·)`. Then `⟨b, 𝓡_{A+M} b⟩` is the greatest value of
  `2⟨b, x⟩ − A(x, x) − A(y(x), y(x))`, attained at `x = ½(𝓡_{A+M} b + 𝓡_{A−M} b)`.
  Route: as operators, the symmetric part of `(A + M)^{−1}` is
  `(A + M)^{−1}A(A − M)^{−1} = (A − MA^{−1}M)^{−1}`, the inverse of the coercive symmetric operator
  of the quadratic form `A(x, x) + A(y(x), y(x))`.
- **No skew part.** For `M = 0` it is the principle that the exact solution maximizes
  `2⟨b, x⟩ − A(x, x)`, used for transport coefficients in Lifshitz–Pitaevskii §10, pp. 33–34. Each
  trial vector `x` gives the lower bound `⟨b, x⟩²/A(x, x)`.

*Needs:* §§2.1 and 2.2.

**Checks.**

- In §2.1's first Check the values are `λ/(λ² + Ω²) ≤ 1/λ`, and the quadratic form of the principle
  is `(λ + Ω²/λ)|x|²`.
- Off-diagonal coefficients are not lowered: `T_12` is `0` for `Ω = 0` and not for `Ω ≠ 0`.

### 2.4 Constraints and subspaces

- **Degenerate forms.** Let `A` be symmetric and nonnegative and coercive on a closed subspace `U`,
  and `M` skew. For `b ∈ V` there is a unique `x ∈ U` with `(A + M)(x, y) = ⟨b, y⟩` for all `y ∈ U`,
  and Layer 2 applies to the forms restricted to `U`. If `U = N^⊥` with `N = ker A` and
  `M(N, U) = 0`, then for `b ∈ U` the equation holds for all `y ∈ V`, and it has no solution in `V`
  for `b ∉ U` when `M(N, V) = 0`.
- **Nested subspaces, no skew part.** For closed subspaces `U₁ ⊆ U₂` with solutions `x₁`, `x₂` of
  the equation for `M = 0`, `⟨b, x₂⟩ − ⟨b, x₁⟩ = A(x₂ − x₁, x₂ − x₁) ≥ 0`. So the lower bounds
  increase with the trial space, with equality exactly if `x₂ ∈ U₁`.
- **Elimination.** For `U = U₁ ⊕ U₂` finite-dimensional and `B = A + M` on `U`, elimination of the
  component in `U₂` gives a coercive form on `U₁`, the Schur complement, whose symmetric part is at
  least the Schur complement of `A`.

*Needs:* §§2.1 and 2.3; Mathlib `Submodule.orthogonal`.

**Checks.**

- *With a skew part the bounds are not monotone.* On `ℝ²` with `A` the identity,
  `M(x, y) = 2⟨Jx, y⟩` and `b = e₁`, the coefficient is `1` for the subspace `ℝe₁` and `1/5` for
  `ℝ²`.
- Elimination, same example: the Schur complement on `ℝe₁` is `1 + 4 = 5`, while that of `A` is `1`.

### 2.5 Relaxation to the response

- Let `c‖x‖² ≤ A(x, x)`, let `ε > 0`, and let `x : [0, ∞) → V` be differentiable with
  `ε⟨x′(t), y⟩ = ⟨b(t), y⟩ − (A + M)(x(t), y)` for all `y`. If `b` is constant,
  `‖x(t) − x̄‖ ≤ e^{−ct/ε}‖x(0) − x̄‖` with `x̄ = 𝓡_{A+M} b`. If
  `x̄(t) = 𝓡_{A+M} b(t)` is differentiable with `‖x̄′(t)‖ ≤ K`, then
  `‖x(t) − x̄(t)‖ ≤ e^{−ct/ε}‖x(0) − x̄(0)‖ + εK/c`. Route: differentiate `‖x − x̄‖²` and use
  Grönwall's inequality.

*Needs:* §2.1; Mathlib `gronwallBound`.

**Checks.**

- `V = ℝ`, `A = c`, `b(t) = ct`: `x̄(t) = t`, `K = 1`, and the solution with `x(0) = 0` is
  `t − (ε/c)(1 − e^{−ct/ε})`, which approaches the bound `ε/c`.
- The rate does not depend on `M`.

## Layer 3: rotations and transport coefficients

### 3.1 Maps of vectors

- **Rotations about an axis in `ℝ³`** (`commute_rotations_iff`). For a unit vector `e`, a linear map
  `L` of `ℝ³` commutes with every rotation that fixes `e` if and only if
  `Lv = κ₀⟨e, v⟩e + κ₁(v − ⟨e, v⟩e) + κ₂ e × v` for numbers `κ_i`, which are unique.
- **All rotations.** For `d ≥ 3` a linear map of `ℝ^d` that commutes with `SO(d)` is a multiple of
  the identity; for `d = 2` it is `κ₁ + κ₂J`; for every `d ≥ 1` a linear map that commutes with
  `O(d)` is a multiple of the identity.
- **An axis in higher dimension.** For `d ≥ 4` the maps that commute with the rotations that fix `e`
  are `κ₀P + κ₁(1 − P)`, `P` the projection onto `ℝe`.

*Needs:* Mathlib `LinearIsometryEquiv`, `crossProduct`.

**Checks.**

- For `d = 2` and a fixed `e` the only rotation is the identity, and every map commutes: this is why
  `d ≥ 3`.
- Adding the reflections that fix `e` removes `κ₂`.

### 3.2 Maps of symmetric trace-free matrices

Let `W` be a symmetric trace-free matrix, `P = e ⊗ e`, `P′ = I − P`, and `K` the matrix of
`v ↦ e × v`. Its parts of weight `0`, `1` and `2` are `W₀ = (3/2)⟨e, We⟩(P − I/3)`,
`W₁ = PWP′ + P′WP` and `W₂ = P′WP′ + ½⟨e, We⟩P′`.

- `W = W₀ + W₁ + W₂`; the parts are symmetric, trace-free and mutually orthogonal for `tr(VW)`, and
  span spaces of dimension `1`, `2` and `2`. The generator `W ↦ KW − WK` of the rotations about `e`
  is `0` on `W₀`, a quarter turn on the parts `W₁`, and twice the quarter turn `W₂ ↦ KW₂` on the
  parts `W₂`.
- **The five coefficients** (`commute_rotations_symm_iff`). A linear map `L` of the symmetric
  trace-free `3 × 3` matrices commutes with `W ↦ QWQᵀ` for every rotation `Q` that fixes `e` if and
  only if `LW = η₀W₀ + η₁W₁ + η₂W₂ + η₃(KW₁ − W₁K) + η₄KW₂` for numbers `η₀, …, η₄`, which are
  unique. Route: `L` commutes with the generator, hence preserves the three parts, on which the
  rotations act through distinct characters.
- **Dissipation.** `tr(W LW) = η₀ tr W₀² + η₁ tr W₁² + η₂ tr W₂²`. So `L` is nonnegative if and only
  if `η₀, η₁, η₂ ≥ 0`, and `L` is symmetric if and only if `η₃ = η₄ = 0`.
- **All rotations.** For `d ≥ 3` a linear map of the symmetric trace-free `d × d` matrices that
  commutes with `SO(d)` is a multiple of the identity; for `d = 2` the space of such maps has
  dimension two, and for `O(2)` one.
- **An axis in higher dimension.** For `d ≥ 4` the space of maps that commute with the rotations
  that fix `e` has dimension three.

The count agrees with Lifshitz–Pitaevskii §13, p. 46, (13.17)–(13.18): of the seven coefficients
there, `η, η₁, …, η₄` belong to trace-free stresses and two to the trace. The basis there is a
different one.

*Needs:* §3.1; Mathlib `Matrix.specialOrthogonalGroup`, `Matrix.trace`.

**Checks.**

- `e = (0, 0, 1)`: `W₀` is `W₃₃` times `diag(−1/2, −1/2, 1)`, `W₁` contains `W₁₃` and `W₂₃`, and
  `W₂` contains `W₁₂` and `(W₁₁ − W₂₂)/2`.
- The matrix `KW₁` alone is not symmetric; `KW₂` is.
- For `d = 2` the extra map is `W ↦ JW`, whose coefficient is the odd, or Hall, viscosity.

### 3.3 The response to equivariant sources

Let a group `G` act on `V` by linear isometries that leave `A` and `M` invariant, let `S` be a
finite-dimensional real inner product space on which `G` acts by isometries, and let `s : S → V` be
linear and equivariant. The *transport tensor* `T(M) : S → S` is given by
`⟨p, T(M)q⟩ = ⟨s(p), 𝓡_{A+M} s(q)⟩`.

- `T(M)` commutes with `G`, `T(−M)` is its transpose, `⟨p, T(M)p⟩ ≥ 0`, and
  `⟨p, T(M)p⟩ ≤ ⟨p, T(0)p⟩`.
- **Vectors.** For `S = ℝ³` and `G` the rotations about `e`, `T(M)` has the form of §3.1 with
  `0 ≤ κ_i(M) ≤ κ_i(0)` for `i = 0, 1`, `κ₀` and `κ₁` even and `κ₂` odd under `M ↦ −M`.
- **Trace-free matrices.** For `S` the symmetric trace-free matrices, `T(M)` has the form of §3.2
  with `0 ≤ η_i(M) ≤ η_i(0)` for `i = 0, 1, 2`, these even and `η₃, η₄` odd under `M ↦ −M`.
- **Isotropic `A`.** If `A` and `s` are equivariant for all of `SO(3)`, then `κ₀(0) = κ₁(0)`,
  `κ₂(0) = 0` and `η₀(0) = η₁(0) = η₂(0)`, `η₃(0) = η₄(0) = 0`.
- **The coefficients along the axis.** If moreover `M(x, ·) = 0` for every `x ∈ V` fixed by the
  rotations about `e`, then `κ₀(M) = κ₀(0)` and `η₀(M) = η₀(0)`: `𝓡_A s(e)` is fixed by these
  rotations, so it also solves the equation with `M`.

*Needs:* §§2.1–2.3, 3.1 and 3.2.

**Checks.**

- `V = S = ℝ³`, `A = λ`, `M(x, y) = Ω⟨e × x, y⟩`, `s` the identity: `κ₀ = 1/λ`, `κ₁ = λ/(λ² + Ω²)`,
  `κ₂ = −Ω/(λ² + Ω²)`.
- `V = S` the trace-free matrices, `M(W, W′) = Ω tr((KW − WK)W′)`: `η₀ = 1/λ`, `η₁ = λ/(λ² + Ω²)`,
  `η₂ = λ/(λ² + 4Ω²)`, `η₃ = −Ω/(λ² + Ω²)`, `η₄ = −2Ω/(λ² + 4Ω²)`. For `λ = 12`, `Ω = 5`:
  `η₁ = 12/169`, `η₂ = 12/244`, `η₃ = −5/169`, `η₄ = −10/244`.

### 3.4 The linearized operators with a rotation term

One species in `d = 3`, `m = 1`, with Maxwellian `M_β` of density `ρ` and `u = 0`, `T = 1/β`, and a
collision form `𝓔` of one of the following kinds:

- Maxwell molecules: `B = b(cos θ)` with `0 < ∫ (1 − ⟨e, σ⟩²)b(⟨e, σ⟩) dσ < ∞`, or a constant Landau
  weight `α > 0`;
- hard potentials: the kernels of §1.3, Boltzmann or Landau, that satisfy the finite-energy
  condition of §1.5, the Landau weights being bounded below by positive constants on compact subsets
  of `(0, ∞)`.

By §§1.2 and 1.3 there is `c > 0` with `c‖h‖² ≤ 𝓔(h, h)` on the orthogonal complement `U` of the
invariants in `L²(M_β)`, and by §1.5 polynomials have finite energy. Let `𝒱 = U ∩ 𝓓`, with `𝓔` as
inner product; by the gap and CollisionInvariantsAndHTheorem §4.1 it is a Hilbert space.

- **Sources.** For `p ∈ ℝ³` let `s(p)(v) = (|v|²/(2T) − 5/2)⟨p, v⟩`, and for a symmetric trace-free
  `W` let `s(W)(v) = ⟨v, Wv⟩`. They are in `𝒱`, equivariant under `O(3)`, with
  `‖s(p)‖² = (5/2)ρT|p|²` and `‖s(W)‖² = 2ρT² tr W²` in `L²(M_β)`.
- **The angular subspaces.** For `l = 1, 2` let `Y_1, …, Y_{2l+1}` be a basis of the harmonic
  polynomials of degree `l`, and let `𝒱_l` be the space of the sums `Σ_i g_i(|v|)Y_i(v)` in `𝒱`,
  with arbitrary radial functions `g_i`. It is `P_l𝒱`, for the projection `P_l` of §1.5, which
  preserves the invariants and hence `U`. So `𝒱_l` is closed in `𝒱` and orthogonal, for `𝓔` and in
  `L²(M_β)`, to the kernel of `P_l`. It contains `s(p)` for `l = 1` and `s(W)` for `l = 2`.
- **The rotation term.** For a unit vector `e` and a harmonic polynomial `Y` of degree `l` let
  `Y_e(v) = ⟨v × e, ∇Y(v)⟩`, which is again harmonic of degree `l`. For a real `Ω` define `𝓜` on the
  sums `Σ_i g_i(|v|)Y_i(v)` in `L²(M_β)` by `𝓜(Σ_i g_iY_i) = Ω Σ_i g_i(Y_i)_e`. It involves no
  derivative of the `g_i`, does not depend on the basis, and is `Ω⟨v × e, ∇h(v)⟩` for differentiable
  `h`. It is skew and bounded by `l|Ω|` in `L²(M_β)`, commutes with rotations about `e`, vanishes on
  functions of `|v|` and `⟨e, v⟩`, and takes `g(|v|)⟨p, v⟩` to `Ωg(|v|)⟨e × p, v⟩` and
  `g(|v|)⟨v, Wv⟩` to `Ωg(|v|)⟨v, (KW − WK)v⟩`.
- **The response.** On `𝒱_l` the form `⟨𝓜h, k⟩` is skew and bounded, by `l|Ω|/c`, and `k ↦ ⟨s, k⟩`
  is bounded for the sources `s`. So §§2.1–3.3 apply to the Hilbert space `𝒱_l`, the form `A = 𝓔`,
  the skew form `⟨𝓜h, k⟩` and the vectors of `𝒱_l` that represent the functionals `⟨s, ·⟩` in the
  inner product `𝓔`. The response `x ∈ 𝒱_l` solves `𝓔(x, k) + ⟨𝓜x, k⟩ = ⟨s, k⟩` for every `k ∈ 𝒱`,
  and the coefficients are the numbers `⟨s′, x⟩` in `L²(M_β)`, `s′` another source.
- **The coefficients.** The response to the sources `s(p)` has the three coefficients `κ_∥ = κ₀`,
  `κ_⊥ = κ₁`, `κ_∧ = κ₂` of §3.1, and the response to the sources `s(W)` the five coefficients
  `η₀, …, η₄` of §3.2, with the signs, parities, bounds and values along the axis of §3.3. The
  coefficients `κ_∥`, `κ_⊥`, `η₀`, `η₁` and `η₂` are positive. For `Ω = 0` there is one coefficient
  of each kind.
- **Lower bounds.** For `Ω = 0` and every `h ∈ 𝒱` with `h ≠ 0`, `⟨p, κ(0)p⟩ ≥ ⟨s(p), h⟩²/𝓔(h, h)`;
  the choice `h = s(p)`, for `p ≠ 0`, is the first Sonine approximation, and nested trial
  spaces give increasing bounds (§2.4). The same holds for the sources `s(W)`.
- **Maxwell molecules.** `s(p) ∈ 𝓗_{1,1}` and `s(W) ∈ 𝓗_{0,2}` for `ρ = β = 1`, so with
  `λ_κ = ρλ_{1,1}` and `λ_η = ρλ_{0,2}` from §1.1 the coefficients are those of §3.3's Checks, with
  `λ = λ_κ` times `(5/2)ρT` for `s(p)` and `λ = λ_η` times `2ρT²` for `s(W)`.

For a gas of charged particles in a magnetic field along `e`, `Ω` is the gyrofrequency, and the heat
conductivities and viscosities are fixed multiples of these coefficients, given by the moments of
the heat flux and the stress; the correspondence is Lifshitz–Pitaevskii §9, p. 28, (9.5)–(9.6), and
§13, pp. 44–46.

*Needs:* §§1.1–1.3, 1.5, 2.1–2.4 and 3.1–3.3; CollisionInvariantsAndHTheorem §§4.1 and 4.2;
SpecialFunctionsHigherSpheres §2.2; Mathlib `crossProduct`.

**Checks.**

- `s(p)` is orthogonal to `⟨p, v⟩`: `E[(|v|²/(2T) − 5/2)v₁²] = 0`, since `E[|v|²v₁²] = 5T²`. With
  `3/2` in place of `5/2` it is not.
- Landau with `α = 1`, `ρ = T = 1`: `κ_⊥ = (5/2) · 8/(64 + Ω²)`, `η₁ = 2 · 12/(144 + Ω²)`,
  `η₂ = 2 · 12/(144 + 4Ω²)`.
- As `Ω → ∞` for Maxwell molecules, `κ_∧ ~ −(5/2)ρT/Ω` does not depend on the collisions, and `κ_⊥`
  decays as `Ω^{−2}`.
- The products `g(|v|)Y(v)` with one `Y` do not form a subspace: for linearly independent `Y₁`, `Y₂`
  of degree `2`, `Y₁ + |v|²Y₂` has angular parts at `|v| = r` with coefficients in the ratio
  `1 : r²`, so it is not such a product. It is in `𝒱₂`.
- Finite energy is needed: for `Φ = 1` and `b = ∞` the inequality of §1.3 holds and `𝒱 = 0`. A
  positive angular moment is needed: for `b = 0` the form is zero on `U`.
- For the Coulomb interaction `𝓔` has no spectral gap (§1.4), and this section does not apply to it
  on all of `𝒱`; on a finite-dimensional space of polynomials orthogonal to the invariants Layer 2
  applies, by CollisionInvariantsAndHTheorem §4.2 and by §1.5.

## Worked examples

1. **Hard spheres in `d = 3`.** The kernel `r/4`: the spectral gap (§1.3), and one conductivity and
   one viscosity with their first Sonine bounds (§3.4).
2. **Maxwell molecules with a rotation term.** The eight coefficients of §3.4 in closed form.

## Downstream consumers

- KineticHypocoercivity's abstract theorem takes a self-adjoint operator with a microscopic spectral
  gap as hypothesis, which §§1.2, 1.3 and 1.5 supply for linearized Boltzmann and Landau operators.
- A roadmap on the Landau equation uses §1.4.
- A roadmap on the hydrodynamic limits of kinetic equations uses all layers for the transport
  coefficients.

## Scope and ownership

Owned here: the diagonalization of the linearized operators for Maxwell molecules, their coercivity
for all kernels, the comparison of the Boltzmann and Landau forms, the density of the finite-energy
spaces, the self-adjoint operators and their harmonic components; the response of a coercive form
with a skew part, with reciprocity, monotonicity and the maximum principle; the linear maps of
vectors and of symmetric trace-free matrices that commute with the rotations about an axis;
transport tensors of equivariant sources, and those of the linearized operators with a rotation
term.

Boundaries with other roadmaps:

- CollisionInvariantsAndHTheorem owns the collision invariants, the entropy production, the
  definition of the forms `𝓔` and of their finite-energy space with its completeness, and the kernel
  of `𝓔`.
- FluidMechanicsAndKineticTheoryDictionary owns the one-species operators for general kernels:
  collision kernels and the bilinear Boltzmann operator (§6.1), the finite momentum-transfer
  condition (§6.3), the Landau kernel (§6.4) and the linearized Boltzmann operator about a general
  background (§6.5). It states no property of the linearized operator beyond its adjoint. The
  operator of §1.5 is its linearization at `M`, conjugated with multiplication by `M`.
- KineticHypocoercivity owns the passage from microscopic coercivity to exponential decay for
  spatially inhomogeneous equations. No spatial variable occurs here.
- [GalerkinMethodsAndLagrangeFiniteElements](../GalerkinMethodsAndLagrangeFiniteElements/README.md)
  (Layer 1) and
  [MixedAndNonconformingFiniteElements](../MixedAndNonconformingFiniteElements/README.md) (Layer 1)
  own discrete well-posedness, quasi-optimality and saddle-point problems. §2.4 concerns the value
  `⟨b, x⟩` and the skew part only.
- [EllipticSystemsAndElasticity](../EllipticSystemsAndElasticity/README.md) (§4.1) owns the
  isotropic elasticity tensor, and
  [QuasilinearHyperbolicSystems](../QuasilinearHyperbolicSystems/README.md) (§9.1) a
  characterization of isotropic tensors. §3.2 concerns the symmetry about an axis; its isotropic
  case in dimension `d` is the limit case of the same argument.
- HermiteExpansionsInPolarCoordinates owns the polar basis of the Gaussian `L²` (§2.2) and its
  Fourier transform (§3.2). The diagonalization of the collision operators in it is §1.1 here.
- SpecialFunctionsHigherSpheres owns spherical harmonics, zonal polynomials and the Funk–Hecke
  formula in every dimension.

Not treated: spectral gaps for several species, the Cauchy problem for the Boltzmann and Landau
equations, convergence to equilibrium for the nonlinear equations, hydrodynamic limits, spatial
inhomogeneity and boundary conditions, inelastic and quantum collisions, and internal degrees of
freedom.

## Exact supplier contracts

### From Mathlib

- `fourierIntegral_gaussian`, with the Fourier transform of integrable functions and its inversion,
  and `Polynomial.hermite` (§1.1).
- `IsCoercive`, `IsCoercive.continuousLinearEquivOfBilin`, `ContinuousLinearMap.flip`,
  `Submodule.orthogonal`, `gronwallBound` (Layer 2).
- `crossProduct`, `Matrix.specialOrthogonalGroup`, `Matrix.trace`, `LinearIsometryEquiv` (Layer 3).

### From Tau Ceti

- `IsCoercive.solutionOfInner`: the Lax–Milgram solution, used as the response operator (Layer 2);
  `ContinuousLinearMap.norm_ringInverse_apply_le_of_coercive`: the bound of its norm (§2.1).
- `ContinuousLinearMap.closedFormOperator`: the self-adjoint operator of a closed form, and
  `InnerProductSpace.formSolutionOperator`: the solution operator of a form on a space that is
  mapped into a Hilbert space (§1.5).
- `TauCeti.HasWeakFDerivOn`: weak derivatives on open sets (§§1.3 and 1.4).

### From TauCetiRoadmap.CollisionInvariantsAndHTheorem

- §3.1: the condition on the Landau weights (§1.5); §4.1: the forms `𝓔`, their symmetry, and the
  finite-energy space with its completeness (Layer 1 and §3.4); §4.2: the kernel (§§1.4, 1.5 and
  3.4). `Suggested.lean` has copies of the definitions that its statements use.

### From TauCetiRoadmap.FluidMechanicsAndKineticTheoryDictionary

- §6.1: collision kernels and the bilinear operator (§§1.1 and 1.3–1.5); §6.3: the finite
  momentum-transfer condition (§1.2); §6.4: the Landau kernel (§§1.1, 1.3 and 1.4).

### From TauCetiRoadmap.SpecialFunctionsHigherSpheres

- §2.2: the decomposition of `L²` of the sphere into harmonics, irreducible under rotations and
  pairwise inequivalent (§§1.1, 1.5 and 3.4); §3.1: zonal polynomials, §3.3: the zonal harmonic, and
  §4.3: the Funk–Hecke formula (§1.1); §4.1: the bound `|P_l| ≤ 1` (§1.2).

### From TauCetiRoadmap.HermiteExpansionsInPolarCoordinates

- §2.2: the basis of the functions `L_n^{(l + d/2 − 1)}(|v|²/2)Y(v)`; §3.2: their Fourier transform
  with the Gaussian weight (§1.1).

### From TauCetiRoadmap.LaguerreJacobi

- §1.1 of [LaguerreJacobi](../LaguerreJacobi/README.md): Laguerre polynomials (§1.1).

## Beyond this roadmap

- Spectral gaps for several species.
- The response for the Coulomb weight with a rotation term, where there is no spectral gap.

## Prior formalization

[lean-plasma](https://github.com/bjbraams/lean-plasma) (B. Braams, Apache 2.0), at the commit
`800389f`, proves the following cases without `sorry`. Module names are relative to `Alpha/`.

- §§2.1, 2.2, 2.4 and 2.5 in finite dimension: `Mathematics/ForMathlib/SkewResponse`,
  `Mathematics/ForMathlib/GalerkinBound`, `Mathematics/ForMathlib/MomentRelaxation`,
  `Plasma/Transport/Reciprocity`.
- §3.2 for the axis `e₃`: `Plasma/Transport/ViscosityCoefficients`.

The targets above are more general, and the statements of that project are not prescriptive.

## References

- C. Baranger and C. Mouhot, *Explicit spectral gap estimates for the linearized Boltzmann and
  Landau operators with hard potentials*, arXiv:math/0607532v1. Page numbers are those of the arXiv
  version.
- E. M. Lifshitz and L. P. Pitaevskii, *Physical Kinetics*, Course of Theoretical Physics 10,
  Pergamon, 1981.
- C. Mouhot, *Explicit coercivity estimates for the linearized Boltzmann and Landau operators*,
  arXiv:math/0607538v1. Page numbers are those of the arXiv version.
