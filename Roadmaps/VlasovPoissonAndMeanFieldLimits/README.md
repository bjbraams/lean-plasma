# Roadmap: the Vlasov–Poisson system and mean-field limits

**Summary.** A large number of particles that interact through pair forces of strength `1/N` is
described in the limit by a density `f(t, x, v)` on phase space that is transported by the force it
produces itself. This roadmap treats the limit equation, the limit, and the case of the Coulomb and
Newton forces in `ℝ³`. The main theorems are the following.

- Let `K(x, y)` be Lipschitz in each variable on a finite-dimensional space, with constants `L₁` and
  `L₂`. For each probability measure `μ₀` with a finite first moment the equation
  `∂ₜμ + div(μ ∫ K(·, y) dμ(y)) = 0` has exactly one solution for all times, and two solutions
  satisfy `W₁(μₜ, νₜ) ≤ e^{(L₁ + L₂)|t|} W₁(μ₀, ν₀)`. The empirical measure of the `N`-particle
  system is a solution. Hence it stays close to `μₜ` if it is close at the start, and particles that
  are independent at the start become independent again in the limit, at each later time.
- For the Vlasov equation `∂ₜf + v·∇ₓf + (F ∗ ρ)·∇ᵥf = 0`, with `ρ = ∫ f dv` and `F` Lipschitz, the
  flow preserves volume, so that all integrals `∫∫ G(f) dx dv` are constant. Momentum, energy and
  angular momentum are conserved for forces with the corresponding symmetry.
- For the Coulomb force, repulsive or attractive, two solutions with bounded densities `ρ` that are
  close at the start satisfy a Hölder estimate in `W₁`, with an exponent that decreases in time. In
  particular a solution with a bounded density is determined by its initial value.
- For nonnegative initial data of class `C¹` with compact support on `ℝ³ × ℝ³`, the
  Vlasov–Poisson system has a unique classical solution for all times, for both signs of the force.
  The velocities on its support grow at most like a power of the time.
- The solution is the limit of systems of `N` particles whose Coulomb force is softened at a length
  `ε_N`, if `ε_N → 0` slowly enough.

Layer 1 is the theory for a Lipschitz kernel on any finite-dimensional space. Layer 2 applies it to
second-order dynamics on phase space and adds volume, densities and conservation laws. Layer 3 has
the estimates of the Coulomb field, the stability theorem, and classical solutions on a short time.
Layer 4 proves the bound of the velocities that makes the solutions global. Layer 5 removes the
softening and proves the particle approximation.

The nearest roadmaps are OptimalTransport, from which the Wasserstein distance and the continuity
equation are taken; FlowMatching, which supplies the theorem that solutions of a linear continuity
equation are pushforwards by the flow; CoulombAndRieszGases, which treats the equilibrium measures
of particles with the same forces and supplies a criterion for the convergence of marginals; and
HardSphereDynamicsAndKineticLimits, where particles collide and the limit is the Boltzmann equation.
IncompressibleFluids has the analogous theory of bounded vorticity in the plane.

## Conventions

- `Z` is a finite-dimensional real normed space with its Borel σ-algebra, and `E` is a
  finite-dimensional real inner product space. Phase space is `E × E`, with points `z = (x, v)`, the
  norm `max(‖x‖, ‖v‖)` of the product, and the product of the Lebesgue measures. From Layer 3 on,
  `E = ℝ³` with its Euclidean norm.
- `W₁` is Tau Ceti's `wassersteinEDist 1`, with values in `[0, ∞]`, for the distance of the norm.
- `meanFieldVelocity K μ z = ∫ K(z, y) dμ(y)`. The kernel is not assumed to be antisymmetric, and
  the value `K(z, z)` is not assumed to be zero.
- "`K` is Lipschitz with constants `L₁` and `L₂`" means that `K(·, y)` is `L₁`-Lipschitz for each
  `y`, and `K(z, ·)` is `L₂`-Lipschitz for each `z`.
- The time is real and the initial time is zero. A statement on `[0, T]` uses one-sided derivatives
  at the end points.
- `F : E → E` is the force between two particles as a function of their difference, and
  `vlasovKernel F ((x, v), (y, w)) = (v, F(x − y))`.
- The Coulomb kernel is `K₃(x) = x/(4π|x|³)`, with `K₃(0) = 0`. Away from zero it is `−∇N₃`
  (`hasGradientAt_newtonianKernel`) for Tau Ceti's `newtonianKernel 3`, `N₃(x) = 1/(4π|x|)`. The
  field of a measure `ρ`, or of a density `ρ` of either sign, is `𝓔[ρ] = K₃ ∗ ρ`, so that
  `div 𝓔[ρ] = ρ`. For a nonnegative density the two definitions agree
  (`coulombField_densityMeasure`).
- The force is `γ𝓔[ρ]` with a real coupling constant `γ`. Charges of one sign have `γ > 0` and
  gravitating masses have `γ < 0`. Equivalently the force is `−∇U` with `−ΔU = γρ` and `U → 0` at
  infinity. Statements without a condition on `γ` hold for both signs.
- `ρ_f(x) = ∫ f(x, v) dv`. In Layers 3 to 5, `‖·‖_p` is the norm in `Lᵖ` of `ℝ³` or `ℝ³ × ℝ³`.
- `m(r) = r(1 − log r)` for `0 < r ≤ 1`, `m(0) = 0` and `m(r) = 1` for `r ≥ 1`. This function is
  continuous, nondecreasing and concave, and `r ≤ m(r)` for `r ≤ 1`.

## Layer 1: the mean-field equation of a Lipschitz kernel

### 1.1 The mean-field flow

**Definition** (`IsMeanFieldFlowOn`). Let `μ₀` be a measure on `Z` and `S` a set of times. A map
`Φ : ℝ → Z → Z` is a mean-field flow of `K` and `μ₀` on `S` if `Φ₀(z) = z`, if
`‖Φₜ(z)‖ ≤ C(1 + ‖z‖)` for `t` in each bounded part of `S`, with a constant `C` that depends on this
part, if `(t, z) ↦ Φₜ(z)` is continuous on `S × Z`, and if for all `t ∈ S` and `z`

    (d/dt) Φₜ(z) = ∫ K(Φₜ(z), Φₜ(y)) dμ₀(y).

Let `K` be Lipschitz with constants `L₁` and `L₂`, and let `μ`, `ν` and `μ₀` be probability measures
with finite first moments.

- **The velocity** (`lipschitzWith_meanFieldVelocity`, `norm_meanFieldVelocity_sub_le`).
  `meanFieldVelocity K μ` is `L₁`-Lipschitz, and
  `‖meanFieldVelocity K μ z − meanFieldVelocity K ν z‖ ≤ L₂ W₁(μ, ν)` for each `z`.
- **Existence and uniqueness** (`exists_isMeanFieldFlowOn`, `IsMeanFieldFlowOn.eqOn`). There is a
  mean-field flow on `ℝ`, and two mean-field flows on an interval that contains zero agree there.
- **Composition** (`IsMeanFieldFlowOn.comp`). If `Φ` is the flow for `μ₀` and `Ψ` is the flow for
  `(Φₛ)_#μ₀`, then `Φ_{s+t} = Ψₜ ∘ Φₛ`.
- **Homeomorphisms** (`IsMeanFieldFlowOn.exists_homeomorph`). Each `Φₜ` is a homeomorphism of `Z`.

For `K` of class `C¹` with bounded derivatives, existence and uniqueness is Theorem 1.3.2 of [G],
where `K` is also assumed antisymmetric; the proof does not use that.

*Proof route* ([G], proof of Theorem 1.3.2). Let `𝓧` be the Banach space of continuous maps
`u : Z → Z` with the norm `sup ‖u(z)‖/(1 + ‖z‖)`. The map
`u ↦ (z ↦ ∫ K(u(z), u(y)) dμ₀(y))` from `𝓧` to itself is Lipschitz with the constant
`L₁ + L₂(1 + ∫ ‖y‖ dμ₀)`. The global Cauchy–Lipschitz theorem in `𝓧` gives a solution with
`u(0) = id`, and evaluation at `z` gives the flow. For uniqueness let `Φ` and `Ψ` be two flows on
`[0, T]`, and `D(t) = ∫ ‖Φₜ − Ψₜ‖ dμ₀`, which is bounded. Integration of the equation gives
`D(t) ≤ (L₁ + L₂)∫₀ᵗ D`, so `D = 0` by Grönwall's inequality. Then `Φₜ(z)` and `Ψₜ(z)` solve the
same equation with a Lipschitz velocity. For negative times replace `K` by `−K`. For the composition
both sides are flows for `(Φₛ)_#μ₀` in the variable `Φₛ(z)`. With `t = −s` it gives the inverse of
`Φₛ`, which is continuous.

*Needs:* Mathlib `ODE_solution_unique_of_mem_Icc_right`, `gronwallBound`; Tau Ceti
`TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one`, `TauCeti.timeDependentFlow`,
`TauCeti.HasFiniteMoment`.

**Checks.**
- `Z = ℝ`, `K(x, y) = y − x`, and `m` the mean of `μ₀`: `Φₜ(x) = m + (x − m)e^{−t}`.
- `Z = ℝ`, `K(x, y) = ax + by`: the mean is `m e^{(a+b)t}`, and
  `Φₜ(x) = (x − m)e^{at} + m e^{(a+b)t}`.
- The first moment is needed: for `K(x, y) = y` and the Cauchy law the velocity is not defined.
- Negative control for the Lipschitz condition: for `K(x, y) = 2√|x|` on `ℝ` and `μ₀ = δ₀`, both
  `Φₜ(0) = 0` and `Φₜ(0) = t²` for `t ≥ 0` solve the equation at `z = 0`.

### 1.2 Solutions as curves of measures

**Definition** (`IsMeanFieldSolutionOn`). A curve `μ` of probability measures with finite first
moments is a solution on `[a, b]` if it is continuous on `[a, b]` in `W₁` and solves Tau Ceti's
`IsContinuityEquation` on `(a, b)` with the velocity field `meanFieldVelocity K μₜ`.

- **The flow gives a solution** (`IsMeanFieldFlowOn.isMeanFieldSolutionOn`). If `Φ` is the
  mean-field flow on `ℝ` for `μ₀`, then `μₜ = (Φₜ)_#μ₀` is a solution on every `[a, b]`.
- **Uniqueness** (`IsMeanFieldSolutionOn.eq_map`). Let `a ≤ 0 ≤ b`, let `μ` be a solution on
  `[a, b]`, and let `Φ` be the mean-field flow for `μ₀` on `[a, b]`. Then `μₜ = (Φₜ)_#μ₀` for
  `t ∈ [a, b]`.
- **Symmetries** (`IsMeanFieldFlowOn.map_symmetry`). Let `R` be an affine bijection of `Z` with the
  linear part `A`, let `σ ∈ {1, −1}`, and let `K(Rx, Ry) = σ A K(x, y)` for all `x` and `y`. If
  `Φ` is the flow for `μ₀`, then `t ↦ R ∘ Φ_{σt} ∘ R⁻¹` is the flow for `R_#μ₀`.
- **Invariant data.** Let moreover `K` be Lipschitz, `μ₀` have a finite first moment, `σ = 1` and
  `R_#μ₀ = μ₀`. Then `R_#μₜ = μₜ` for all `t`, by uniqueness of the flow.

*Proof route.* The velocity at `Φₜ(z)` is `∫ K(Φₜ(z), y) dμₜ(y)`, by the change of variables in the
definition of the flow. So `Φ` is the flow of a field that is Lipschitz in `z` and continuous in
`t`, and its pushforwards solve the continuity equation. For uniqueness put
`b(t, z) = meanFieldVelocity K μₜ z`. This field is `L₁`-Lipschitz in `z`, and continuous in `t` by
§1.1. The linear theorem of FlowMatching gives `μₜ = (Ψₜ)_#μ₀` for the flow `Ψ` of `b`. Hence `Ψ`
satisfies the equation of a mean-field flow for `μ₀`, and `Ψ = Φ` by §1.1. This is the case `a = 0`.
For `[a, 0]` consider `μ₋ₜ`, which is a solution for the kernel `−K`. The symmetry is verified by
differentiation.

*Needs:* §1.1; FlowMatching §1.4; Tau Ceti `TauCeti.IsContinuityEquation`,
`TauCeti.IsFlowOn.isContinuityEquation_map`.

**Checks.**
- `μ₀ = δ_a`: the solution is `δ_{x(t)}` with `x′ = K(x, x)` and `x(0) = a`.
- `K(x, y) = y − x` on `ℝ`, `μ₀ = N(m, s²)`: `μₜ = N(m, s²e^{−2t})`.
- Translations: for `K(x, y) = k(x − y)` and `R(x) = x + a`, `σ = 1`.
- Negative control for the sign `σ`: for `K(x, y) = y − x` on `ℝ` the reflection `R(x) = −x` has
  `σ = 1`, and no affine bijection has `σ = −1`, since `K(Rx, Ry) = A(y − x)` for all of them.

### 1.3 Dobrushin's estimate

- **The estimate for couplings** (`IsMeanFieldFlowOn.lintegral_edist_le`). Let `Φ` and `Ψ` be the
  flows for `μ₀` and `ν₀`, and `π` a coupling of these. Then
  `∫ ‖Φₜ(x) − Ψₜ(y)‖ dπ(x, y) ≤ e^{(L₁ + L₂)|t|} ∫ ‖x − y‖ dπ(x, y)` for all `t`.
- **Dobrushin's estimate** (`wassersteinEDist_map_le_exp_mul`).
  `W₁((Φₜ)_#μ₀, (Ψₜ)_#ν₀) ≤ e^{(L₁ + L₂)|t|} W₁(μ₀, ν₀)` for all `t`
  ([G], Theorem 1.4.3, with `L₁ = L₂ = L`; [D]).

*Proof route* ([G], proof of Theorem 1.4.3). Since both marginals of `π` are integrated,

    (d/dt)(Φₜ(x) − Ψₜ(y)) = ∫ (K(Φₜ(x), Φₜ(x′)) − K(Ψₜ(y), Ψₜ(y′))) dπ(x′, y′),

and the norm of the integrand is at most `L₁‖Φₜ(x) − Ψₜ(y)‖ + L₂‖Φₜ(x′) − Ψₜ(y′)‖`. Integrate over
`[0, t]` and over `π`, and apply Grönwall's inequality. The pushforward of `π` by `(Φₜ, Ψₜ)` is a
coupling of the two measures at time `t`. Take the infimum over `π`.

*Needs:* §1.1; Mathlib `gronwallBound`; Tau Ceti `TauCeti.wassersteinEDist`,
`TauCeti.wassersteinEDist_map_le_eLpNorm`.

**Checks.**
- Equality holds for `t ≥ 0` for `Z = ℝ`, `K(x, y) = L₁x + L₂y`, `μ₀ = δ_a` and `ν₀ = δ_b`: the two
  points are `a e^{(L₁+L₂)t}` and `b e^{(L₁+L₂)t}`.
- `K = 0`: the distance is constant.
- The constant `L₁` alone is not enough: for `K(x, y) = y` one has `L₁ = 0`, and the distance of
  `δ_a` and `δ_b` grows like `e^t`.

### 1.4 Particle systems and the mean-field limit

**Definition** (`IsParticleSolutionOn`). For a finite nonempty index set `ι` with `N` elements,
`z : ℝ → ι → Z` is a solution of the particle system on `S` if `zᵢ′ = N⁻¹ ∑ⱼ K(zᵢ, zⱼ)` for `t ∈ S`
and all `i`. The sum contains the term `j = i`.

- **Existence** (`exists_isParticleSolutionOn`). For each initial value there is a unique solution
  on `ℝ` ([G], Theorem 1.3.1, for antisymmetric `K` of class `C¹`).
- **The empirical measure is a solution** (`IsParticleSolutionOn.eq_flow`). Let `z` be a solution
  on `ℝ`, and `Φ` the mean-field flow for the empirical measure `N⁻¹∑ᵢ δ_{zᵢ(0)}`. Then
  `zᵢ(t) = Φₜ(zᵢ(0))`, and the empirical measure at time `t` is the pushforward by `Φₜ` of the one
  at time zero ([G], Proposition 1.3.3).
- **Mean-field limit** (`tendsto_wassersteinEDist_empirical`). Let `μ₀` have a finite first moment,
  and let the empirical measures `μ₀ᴺ` of initial values satisfy `W₁(μ₀ᴺ, μ₀) → 0`. Then
  `sup_{|t| ≤ T} W₁(μₜᴺ, μₜ) → 0` for each `T` ([G], Theorem 1.4.4, for a probability density).
- **Random initial values** (`ae_tendsto_wassersteinEDist_empirical`). Let `Y₁, Y₂, …` be
  independent with the law `μ₀`. For almost every sample the solutions that start at
  `(Y₁, …, Y_N)` satisfy the conclusion of the mean-field limit ([G], Theorem 1.4.5 for the
  convergence at time zero, with Theorem 1.4.4).

*Proof route.* The vector field of the particle system on `Z^N` is Lipschitz. The curve `Φₜ(zᵢ(0))`
satisfies the particle system, since the integral over the empirical measure is the mean over `ι`.
The limit is Dobrushin's estimate. Tau Ceti's form of Varadarajan's theorem for `W₁` gives the
convergence at time zero for almost every sample.

*Needs:* §§1.1–1.3; Tau Ceti `TauCeti.Probability.empiricalMeasureOfFintype`,
`TauCeti.Probability.empiricalMeasure`, `TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae`.

**Checks.**
- `N = 1`: `z′ = K(z, z)`. If the term `j = i` is left out, the single particle does not move, and
  the empirical measure is a solution only if `K(z, z) = 0` along the motion.
- `N = 2`, `K(x, y) = y − x` on `ℝ`: the difference `z₁ − z₂` is `(z₁ − z₂)(0)e^{−t}` and the mean
  is constant.
- Negative control: without `W₁(μ₀ᴺ, μ₀) → 0` the conclusion fails at `t = 0`.

### 1.5 Propagation of chaos

- **Expectation of the distance** (`tendsto_lintegral_wassersteinEDist_empirical`). For the random
  initial values of §1.4 and each `t`, the expectation of `W₁(μₜᴺ, μₜ)` tends to zero as `N → ∞`.
- **Rate.** By Dobrushin's estimate this expectation is at most `e^{(L₁ + L₂)|t|}` times the
  expectation of `W₁(μ₀ᴺ, μ₀)`.
- **Propagation of chaos** (`tendsto_marginal_particle`). Let `Pₜᴺ` be the law on `Z^N` of the
  particles at time `t`, with independent initial values of law `μ₀`. For each `k` the law of the
  first `k` particles under `Pₜᴺ` converges weakly to `μₜ^{⊗k}` as `N → ∞` ([G], Theorem 1.6.3,
  for a density with a finite moment of order `d + 5`; a finite first moment is enough here).

*Proof route.* The rate is the expectation of Dobrushin's estimate. The expectation at time
zero tends to zero, since `W₁(μ₀ᴺ, μ₀) → 0` almost surely and
`W₁(μ₀ᴺ, μ₀) ≤ N⁻¹∑ᵢ ‖Yᵢ‖ + ∫ ‖y‖ dμ₀`, whose right-hand side converges in `L¹` by the law of large
numbers in `L¹`. The particle system commutes with permutations of the particles, so `Pₜᴺ` is
invariant under permutations. By the first part the empirical measure at time `t` converges in
probability to `μₜ`. The criterion of CoulombAndRieszGases for exchangeable laws gives the limits of
the marginals.

*Needs:* §§1.3, 1.4; CoulombAndRieszGases §2.2; Mathlib `ProbabilityTheory.strong_law_Lp`.

**Checks.**
- `t = 0`: the marginals are `μ₀^{⊗k}` for every `N ≥ k`.
- For finite `N` the particles are not independent at `t > 0`: for `K(x, y) = y − x` on `ℝ`,
  centred initial values with variance one, and `i ≠ j`, the covariance of `zᵢ(t)` and `zⱼ(t)` is
  `(1 − e^{−2t})/N`.
- The constant kernel `K = c`: the particles stay independent, and `μₜ` is a translate of `μ₀`.

## Layer 2: the Vlasov equation on phase space

### 2.1 The flow on phase space

Let `F : E → E` be `L`-Lipschitz and `μ₀` a probability measure on `E × E` with a finite first
moment. The kernel `vlasovKernel F` is Lipschitz with the constants `max(1, L)` and `L`
(`isLipschitzKernel_vlasovKernel`), and Layer 1 applies. Write `Φₜ(x, v) = (Xₜ, Vₜ)`,
`μₜ = (Φₜ)_#μ₀`, and `ρₜ` for the image of `μₜ` under `(x, v) ↦ x`.

- **Newton's equations** (`IsMeanFieldFlowOn.hasDerivAt_vlasov`). The equation of the flow is
  `X′ = V`, `V′ = ∫ F(X − y) dρₜ(y)`. The particle system is
  `xᵢ″ = N⁻¹∑ⱼ F(xᵢ − xⱼ)`.
- **Volume** (`measurePreserving_vlasovFlow`). Each `Φₜ` preserves the Lebesgue measure of `E × E`.
- **Densities** (`map_withDensity_vlasovFlow`). If `μ₀` has the density `f₀`, then `μₜ` has the
  density `fₜ = f₀ ∘ Φₜ⁻¹`.
- **Integrals of the density** (`lintegral_comp_vlasovDensity`). For every measurable
  `G : [0, ∞] → [0, ∞]`, the integral `∫∫ G(fₜ) dx dv` does not depend on `t`. All norms `‖fₜ‖_p`
  are therefore constant.
- **Time reversal** (`vlasovFlow_neg`). Let `R(x, v) = (x, −v)`. The flow for `R_#μ₀` is
  `t ↦ R ∘ Φ_{−t} ∘ R`.
- **Galilean invariance** (`vlasovFlow_galilean`). Let `R_t(x, v) = (x + a + tu, v + u)` for
  `a, u ∈ E`. The flow for `(R₀)_#μ₀` is `t ↦ R_t ∘ Φₜ ∘ R₀⁻¹`.

*Proof route.* The velocity field `(v, b(t, x))` with `b(t, x) = ∫ F(x − y) dρₜ(y)` is Lipschitz in
`(x, v)` and continuous in `t`. Let `χ_δ` be a mollifier on `E`. The field `(v, (χ_δ ∗ b)(t, x))` is
of class `C¹` in space, and the trace of its derivative is zero, so its flow on `[0, T]` preserves
volume by Tau Ceti's form of Liouville's theorem. Since `‖χ_δ ∗ b − b‖ ≤ Lδ`, these flows converge
uniformly to `Φ` as `δ → 0`, and a uniform limit of maps that preserve volume preserves volume.
Time reversal is §1.2 with `σ = −1`, and gives the negative times.

*Needs:* §§1.1, 1.2; Tau Ceti `TauCeti.IsFlowOn.measurePreserving`,
`TauCeti.IsFlowOn.tendstoUniformlyOn_of_logLipschitzWith`,
`MeasureTheory.MeasurePreserving.of_tendstoUniformly`.

**Checks.**
- `F = 0`: `Φₜ(x, v) = (x + tv, v)` and `fₜ(x, v) = f₀(x − tv, v)`.
- `F(z) = −ω²z` with `ω > 0`. Let `x̄` and `v̄` be the means of `μ₀`. Then
  `Xₜ = x̄ + tv̄ + (x − x̄)cos ωt + (v − v̄)ω⁻¹ sin ωt`, and the determinant is
  `cos² ωt + sin² ωt = 1`.
- Volume depends on the form of the kernel: for `K((x, v), (y, w)) = (v, −v)` the flow contracts
  volume by the factor `e^{−t dim E}`.

### 2.2 Classical solutions

- **Flows of class `C¹` in time and space** (`contDiffOn_flow`). Let `S ∋ 0` be an interval with
  more than one point, and let `b : S × Z → Z` be continuous, with a derivative `D_z b` that is
  continuous on `S × Z` and bounded. Let `Φ` be the flow of `b` on `S` with `Φ₀ = id`. Then
  `(t, z) ↦ Φₜ(z)` and `(t, z) ↦ Φₜ⁻¹(z)` are of class `C¹` on `S × Z`.
- **Classical solutions** (`hasFDerivAt_vlasovDensity`). Let `F` be of class `C¹` with a bounded
  derivative, and `f₀` a probability density of class `C¹` with a finite first moment. Then
  `f(t, x, v) = f₀(Φₜ⁻¹(x, v))` is of class `C¹` on `ℝ × E × E`, and

      ∂ₜf + v·∇ₓf + b(t, x)·∇ᵥf = 0,    b(t, x) = ∫∫ F(x − y) f(t, y, w) dy dw.


For the last two statements let `S` be an interval with more than one point. Let `f` be of class
`C¹` on `S × E × E`, with supports that are bounded uniformly for `t` in compact subsets of `S`, let
`b : S × E → E` be continuous, and let `∂ₜf + v·∇ₓf + b·∇ᵥf = 0` (`IsPhaseTransportOn`). This covers
the solutions of the second statement with `f₀` of compact support, and the classical solutions of
§3.4.

- **Velocity moments** (`IsPhaseTransportOn.contDiffOn_moment`). For continuous `g` on `E` with
  values in a Banach space, `∫ f(t, x, v)g(v) dv` is of class `C¹` on `S × E`.
- **Balance laws** (`hasDerivAt_density_add_div_current`, `hasDerivAt_current_add_div_stress`). Put
  `ρ = ∫ f dv`, `j = ∫ v f dv` and `Πᵢₖ = ∫ vᵢvₖ f dv`. Then `∂ₜρ + div j = 0` and
  `∂ₜjᵢ + ∑ₖ ∂ₖΠᵢₖ = ρbᵢ`.

*Proof route.* On `[0, T] ⊆ S` Tau Ceti gives that `Φₜ` is differentiable in `z`, and that `DΦₜ(z)`
is continuous in `(t, z)`. For `[−T, 0]` reverse the time. Since `∂ₜΦₜ(z) = b(t, Φₜ(z))` is also
continuous, `Φ` is of class `C¹` jointly. The derivative is invertible by Liouville's formula, and
the inverse function theorem for `(t, z) ↦ (t, Φₜ(z))` gives the statement for `Φₜ⁻¹`; at an end
point of `S` extend `b` by its value there. In the second statement
`D_x b(t, x) = ∫ DF(x − y) dρₜ(y)` is bounded, and continuous in `(t, x)` by the weak continuity of
`ρₜ`. Differentiate `f(t, Φₜ(z)) = f₀(z)` in `t`. The last two statements follow by differentiation
under the integral, and integration by parts in `v`.

*Needs:* §2.1; Tau Ceti `TauCeti.IsFlowOn.differentiable`,
`TauCeti.IsFlowOn.hasDerivWithinAt_fderiv`, `TauCeti.IsFlowOn.continuousOn_fderiv`,
`TauCeti.IsFlowOn.det_fderiv`; Mathlib `hasFDerivAt_integral_of_dominated_of_fderiv_le`,
`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `HasStrictFDerivAt.to_localInverse`.

**Checks.**
- `F = 0`, `E = ℝ`, `f₀(x, v) = (2π)⁻¹e^{−(x² + v²)/2}`: `ρₜ` is the density of `N(0, 1 + t²)`, and
  `j = xtρ/(1 + t²)`.
- Negative control for the sign: `f₀(x + tv, v)` solves `∂ₜf − v·∇ₓf = 0`.

### 2.3 Conservation laws

Let `μₜ` be the solution of §2.1.

- **Momentum** (`integral_snd_vlasov`, `integral_fst_vlasov`). If `F(−z) = −F(z)`, then `∫ v dμₜ` is
  constant, and `∫ x dμₜ = ∫ x dμ₀ + t∫ v dμ₀`.
- **Energy** (`vlasovEnergy_eq`). Let `F = −∇W` with `W` even of class `C¹`, and let `μ₀` have a
  finite second moment. Then `½∫ |v|² dμₜ + ½∫∫ W(x − y) dρₜ(x) dρₜ(y)` is constant.
- **Angular momentum** (`integral_inner_skew_vlasov`). Let `μ₀` have a finite second moment, let
  `A : E → E` be linear and skew-adjoint, and let `F` be odd with `⟨Az, F(z)⟩ = 0` for all `z`. Then
  `∫ ⟨Ax, v⟩ dμₜ` is constant. If `F(z)` is a multiple of `z` for each `z`, this holds for every
  skew-adjoint `A`.

*Proof route.* The flow has linear growth, so second moments remain finite and the integrals may be
differentiated in `t`. The derivative of the momentum is `∫∫ F(x − y) dρₜ dρₜ`, which vanishes after
exchange of `x` and `y`. The derivative of the kinetic energy is `∫∫ v·F(x − y) dμₜ dρₜ`. That of
the potential energy is `½∫∫ ∇W(x − y)·(v − w) dμₜ dμₜ = ∫∫ v·∇W(x − y) dμₜ dρₜ`, since `∇W` is odd.
For the angular momentum `⟨Av, v⟩ = 0`, and the remaining term is
`½∫∫ ⟨A(x − y), F(x − y)⟩ dρₜ dρₜ = 0`.

*Needs:* §2.1; Mathlib `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.

**Checks.**
- `F(z) = −ω²z`, `W = ω²|z|²/2`: the energy is `½∫ |v|² dμ + ½ω²∫ |x − x̄|² dμ`. For the explicit
  flow of §2.1 in dimension one, with uncorrelated `x` and `v`, zero means, and variances `a` and
  `b`, both terms together are `½(b + ω²a)` at every time.
- The factor `½` in front of the double integral is needed: with the factor one the quantity in the
  previous item would be `½b + ω²a` at `t = 0` and `½ω²a + b` at `ωt = π/2`.
- Negative control for oddness: for the constant force `F = c` the momentum is `∫ v dμ₀ + tc`.

### 2.4 Stationary solutions

- **Functions of the energy** (`vlasovFlow_map_eq_of_energy`). Let `F = −∇W` be Lipschitz, with `W`
  even of class `C¹`. Let `f₀` be a probability density with a finite second moment such that
  `f₀(x, v) = φ(½|v|² + U(x))` with a measurable `φ : ℝ → [0, ∞)` and
  `U(x) = ∫∫ W(x − y) f₀(y, w) dy dw`. Then `μₜ = μ₀` for all `t`.
- **Invariant measures** (`vlasovFlow_map_eq_of_invariant`). More generally, let `μ₀` be a
  probability measure with a finite first moment, `Ψ` the flow of the time-independent field
  `(v, ∫ F(x − y) dρ₀(y))`, and `(Ψₜ)_#μ₀ = μ₀` for all `t`. Then `μₜ = μ₀` for all `t`.

*Proof route.* In the second statement `Ψ` satisfies the equation of the mean-field flow for `μ₀`,
so `Ψ = Φ` by uniqueness. In the first statement `½|v|² + U(x)` is constant along `Ψ`, since
`∇U = −∫ F(· − y) dρ₀(y)`. So `f₀ ∘ Ψₜ = f₀`, and since `Ψₜ` preserves volume, `μ₀` is invariant.

*Needs:* §§1.1, 2.1.

**Checks.**
- `E = ℝ`, `F(z) = −z`, `f₀ = (2π)⁻¹e^{−(x² + v²)/2}`: `U(x) = ½(x² + 1)`, and `f₀ = φ(½v² + U)`
  with `φ(h) = (2π)⁻¹e^{½ − h}`.
- Negative control: for the same force, `f₀` the density of `N(0, 1) ⊗ N(0, 4)` is not stationary.
  The variance of `x` is `cos² t + 4 sin² t`.

## Layer 3: the Coulomb force

### 3.1 Bounds of the field

Let `ρ : ℝ³ → ℝ` be integrable. It may take both signs, so that the bounds apply to the difference
of two densities.

- **Uniform bound** (`norm_coulombField_le`). If `ρ` is bounded, then
  `‖𝓔[ρ]‖_∞ ≤ (3/4π)^{1/3}‖ρ‖₁^{1/3}‖ρ‖_∞^{2/3}`.
- **Bound with `L^{5/3}`** (`norm_coulombField_le_five_thirds`). If `ρ` is bounded, then
  `‖𝓔[ρ]‖_∞ ≤ C‖ρ‖_{5/3}^{5/9}‖ρ‖_∞^{4/9}` with a universal constant `C`.
- **The potential** (`newtonianConvolution_le`). If `ρ ∈ L^{5/3}`, then
  `‖N₃ ∗ ρ‖_∞ ≤ C‖ρ‖₁^{1/6}‖ρ‖_{5/3}^{5/6}` with a universal constant `C`.
- **Field energy** (`integral_normSq_coulombField`). If `ρ` is bounded, then `𝓔[ρ]` is square
  integrable and `∫ |𝓔[ρ]|² dx = ∫∫ N₃(x − y)ρ(x)ρ(y) dx dy`.

For the second bound compare Lemma 4.2(e) of [RR], for a periodic density.

*Proof route.* For fixed `x` the integral of `|ρ(y)|/(4π|x − y|²)`, among densities with given
`‖ρ‖₁` and bound `‖ρ‖_∞`, is largest if `|ρ| = ‖ρ‖_∞` on a ball with centre `x`. If `r` is its
radius, the integral is `r‖ρ‖_∞`. For the other two bounds divide the integral at `|x − y| = r`, use
Hölder's inequality for the part where the `L^{5/3}` norm enters, and choose
`r^{9/5} = ‖ρ‖_{5/3}/‖ρ‖_∞` and `r^{6/5} = ‖ρ‖₁/‖ρ‖_{5/3}`. For the field energy let first `ρ` be
smooth with compact support and integrate by parts on a ball. The boundary term is `O(1/r)` by Tau
Ceti's bounds of the potential and its gradient away from the support. Then approximate `ρ` in `L¹`
by smooth densities with compact support that are bounded in `L^∞`; the fields converge uniformly by
the first bound, applied to differences.

*Needs:* Mathlib `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`; Tau Ceti
`TauCeti.newtonianKernel`, `TauCeti.hasFDerivAt_newtonianKernel`,
`TauCeti.laplacian_newtonianKernel_convolution`,
`TauCeti.norm_fderiv_newtonianKernel_convolution_le`,
`TauCeti.norm_newtonianKernel_convolution_le`.

**Checks.**
- `ρ` the indicator of the unit ball: `𝓔[ρ](x) = x/3` for `|x| ≤ 1` and `x/(3|x|³)` outside, and
  both sides of the identity for the field energy are `8π/15`.
- The proof of the first bound gives a bound of `∫ ρ(y)/(4π|x − y|²) dy`. For this integral the
  constant is sharp: for the same `ρ` and `x = 0` both sides are `1`.
- A density with both signs: for `ρ(y) = y₁` on the unit ball and zero outside, `∫ ρ = 0` and
  `𝓔[ρ](0) = (−1/6, 0, 0)`. The norm `‖ρ‖₁` cannot be replaced by `|∫ ρ|`.
- Scaling `ρ(x) → ρ(x/λ)` multiplies `𝓔` by `λ`. The right-hand sides scale as `λ^{3·1/3}` and
  `λ^{(9/5)(5/9)}`, which are both `λ`.

### 3.2 Modulus of continuity and regularity

Let `ρ : ℝ³ → ℝ` be integrable and bounded, of either sign, and let `m` be the modulus of the
conventions.

- **Averages of differences of the kernel** (`lintegral_mul_norm_coulombKernel_sub_le`). There is a
  universal constant `C` such that for all `a, b ∈ ℝ³`

      ∫ |ρ(x)| |K₃(x − a) − K₃(x − b)| dx ≤ C(‖ρ‖₁ + ‖ρ‖_∞) m(|a − b|).

- **Log-Lipschitz bound** (`logLipschitzWith_coulombField`).
  `|𝓔[ρ](a) − 𝓔[ρ](b)| ≤ C(‖ρ‖₁ + ‖ρ‖_∞) m(|a − b|)` for all `a, b ∈ ℝ³`. In particular `𝓔[ρ]` is
  log-Lipschitz in the sense of Tau Ceti.
- **Regular densities** (`contDiff_coulombField`). If `ρ` is of class `C¹` with compact support,
  then `𝓔[ρ]` is of class `C¹`, `div 𝓔[ρ] = ρ`, and the derivative of `𝓔[ρ]` is symmetric.
- **Bound of the derivative** (`norm_fderiv_coulombField_le`). There is a universal constant `C`
  such that for `ρ` of class `C¹` with compact support and `0 < r ≤ 1`

      ‖D𝓔[ρ]‖_∞ ≤ C(‖ρ‖₁ + ‖ρ‖_∞(1 + log(1/r)) + r‖∇ρ‖_∞)

  (compare [RR], Lemma 4.2(c) and (d), for a periodic density). With `r = min(1, 1/‖∇ρ‖_∞)` this
  gives `‖D𝓔[ρ]‖_∞ ≤ C(1 + ‖ρ‖₁ + ‖ρ‖_∞(1 + log⁺ ‖∇ρ‖_∞))`.

*Proof route.* Let `d = |a − b| ≤ ½`. Where `|x − a| ≤ 2d`, bound the two kernels separately; the
integrals are at most `2d‖ρ‖_∞` and `3d‖ρ‖_∞`. Where `|x − a| > 2d`, the mean value theorem gives
`|K₃(x − a) − K₃(x − b)| ≤ Cd|x − a|⁻³`. The integral of this over `2d < |x − a| < 1` is at most
`Cd‖ρ‖_∞ log(1/(2d))`, and that over `|x − a| ≥ 1` is at most `Cd‖ρ‖₁`. For `d > ½` the integral is
bounded by §3.1. Since `K₃` is odd, the second statement follows from the first. For regular
densities `D𝓔[ρ] = K₃ ∗ ∇ρ`. If `ρ` is of class `C²`, Tau Ceti's theorem for the Laplacian of
`N₃ ∗ ρ` gives `div 𝓔[ρ] = ρ`. In general mollify `ρ`: the fields and their derivatives converge
uniformly, by the first bound of §3.1 applied to the differences of the densities and of their
gradients. For the bound of `D𝓔[ρ]` divide the integral at the radii `r` and `1`. Inside `r` use
`∇ρ`. Outside, integrate by parts, and use that `|DK₃(x)| ≤ C|x|⁻³`.

*Needs:* §3.1; Mathlib `HasCompactSupport.contDiff_convolution_right`; Tau Ceti
`TauCeti.LogLipschitzWith`, `TauCeti.laplacian_newtonianKernel_convolution`.

**Checks.**
- The field of the unit ball in §3.1 is Lipschitz, although its density is not continuous.
- Boundedness of `ρ` is needed: for `ρ(x) = |x|⁻²` on the unit ball, `𝓔[ρ](x) = x/|x|²` there, which
  is not bounded.
- Negative control for the exponent: the kernel `|x|⁻³` in place of `|x|⁻²` is not locally
  integrable, and the first bound of the route is then infinite.

### 3.3 Stability and uniqueness for bounded densities

Consider mean-field flows of `vlasovKernel (γK₃)` on `[0, T]` for probability measures on
`ℝ³ × ℝ³`. Such a flow has density bound `M` if `ρₜ ≤ M dx` for all `t ∈ [0, T]`.

- **Stability** (`exists_wassersteinEDist_le_of_density_le`). For all `γ` and `M` there is a
  constant `A` with the following property. Let `Φ` and `Ψ` be flows for `μ₀` and `ν₀` with density
  bound `M`, and let `t ∈ [0, T]` satisfy `W₁(μ₀, ν₀) ≤ exp(1 − e^{At})`. Then

      W₁((Φₜ)_#μ₀, (Ψₜ)_#ν₀) ≤ e^{1 − e^{−At}} W₁(μ₀, ν₀)^{e^{−At}}.

- **Uniqueness of the flow** (`IsMeanFieldFlowOn.eqOn_of_density_le`). Two flows for the same `μ₀`
  with bounded densities agree on `[0, T]`.
- **Weak solutions** (`IsContinuityEquation.eq_map_of_density_le`). Let `μ` be a weakly continuous
  curve of probability measures on `[0, T]` with `ρₜ ≤ M dx` that solves the continuity equation
  with the velocity `(v, γ𝓔[ρₜ](x))`. Then there is a flow `Φ` for `μ₀` with density bound `M`,
  and `μₜ = (Φₜ)_#μ₀`. In particular two such solutions with the same initial value are equal.

Stability in `W₁` is Theorem 1.6 of [CISS] for solutions that are transported by their flow, with a
modulus that is defined by an integral, and Theorem 1.1 of [HM] for weak solutions. Both allow
classes of unbounded densities. The estimate above is the form that Osgood's lemma gives for bounded
densities. For these Remark 1.7 of [HM] has an exponent that does not tend to zero,
`C W₁(μ₀, ν₀)^{1/2} e^{Ct²}(1 + t|log W₁(μ₀, ν₀)|)` up to times of order `|log W₁(μ₀, ν₀)|^{1/2}`,
which uses that the equation is of second order. The representation of weak solutions by the flow is
(2.6) of [HM]. Here the continuity equation is Tau Ceti's, which includes that `∫₀ᵀ∫ |v| dμₜ dt` is
finite. Uniqueness without this condition is Theorem 1.1 of [L], which is proved there with `W₂` and
an estimate of the field in `L²`. The proof below uses `W₁` and §3.2, as in the theory of bounded
vorticity in the plane.

*Proof route.* Let `π` be an optimal coupling of `μ₀` and `ν₀`, write `Φₜ = (X, V)` and
`Ψₜ = (Y, W)`, and let `D(t) = ∫ ‖Φₜ(z) − Ψₜ(z′)‖ dπ(z, z′)`. The difference of the fields is

    (𝓔[ρ₁](X) − 𝓔[ρ₁](Y)) + (𝓔[ρ₁](Y) − 𝓔[ρ₂](Y)).

The first term is at most `C(1 + M)m(|X − Y|)`. The integral of the second term over `π` is at most

    ∫ (∫ ρ₂(x)|K₃(x − X(ζ)) − K₃(x − Y(ζ′))| dx) dπ(ζ, ζ′) ≤ C(1 + M)∫ m(|X(ζ) − Y(ζ′)|) dπ(ζ, ζ′).

The function `m` is concave, so Jensen's inequality bounds both by `C(1 + M)m(D)`. Hence
`D(t) ≤ D(0) + A∫₀ᵗ m(D(s)) ds` as long as `D ≤ 1`, and Osgood's lemma gives the bound, since
`D′ = AD(1 − log D)` has the solution `e^{1 − e^{−At}}D(0)^{e^{−At}}`. If `μ₀ = ν₀` then `D = 0`,
the fields agree, and the two flows solve the same equation with a log-Lipschitz field. For weak
solutions the field `b = (v, γ𝓔[ρₜ])` is continuous in `t` by §3.2 and the weak continuity of `ρₜ`.
Let `𝓔ᵟ` be the mollification of `𝓔[ρₜ]` in `x` at the length `δ`, and `bᵟ = (v, γ𝓔ᵟ)`. By Tau
Ceti's lemmas `|bᵟ − b| ≤ Cδ^{1/2}`, and `bᵟ` is Lipschitz with a constant `C(1 + log(1/δ))`. For
`ψ ∈ C_c^∞` solve the transport equation of `bᵟ` backwards from `ψ` at time `τ`. The solution is of
class `C¹` in time and space by §2.2, and its support is compact, so after a cutoff in time it is a
test function in the identity with end-point terms. Its derivative is at most `Cδ^{−Cτ}`, so the
error `Cδ^{1/2 − Cτ}` tends to zero for small `τ`, and the flows of `bᵟ` converge uniformly to the
flow of `b`. This gives `μ_τ = (Φ_τ)_#μ₀` for small `τ`, and a finite number of steps covers
`[0, T]`. Tau Ceti has the same argument for a bounded field and measures with a density; here the
field is unbounded in `v`, and `μ₀` need not have a density.

*Needs:* §§1.1, 2.2, 3.2; Mathlib `ConcaveOn.le_map_integral`; Tau Ceti `TauCeti.bihari`,
`TauCeti.exists_isFlowOn_of_logLipschitzWith`, `TauCeti.IsFlowOn.eqOn_of_logLipschitzWith`,
`TauCeti.IsFlowOn.tendstoUniformlyOn_of_logLipschitzWith`,
`TauCeti.lipschitzWith_normed_convolution_of_logLipschitzWith`,
`TauCeti.dist_normed_convolution_le_of_logLipschitzWith`, `TauCeti.IsContinuityEquation`,
`TauCeti.IsContinuityEquation.intervalIntegral_integral_fderiv_eq_sub`,
`TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist_of_ne_top`,
`TauCeti.wassersteinEDist_map_le_eLpNorm`.

**Checks.**
- `γ = 0`: the flow is `(x + tv, v)`, and `W₁` grows at most by the factor `1 + t`.
- The bound at the end of its range: for `W₁(μ₀, ν₀) = exp(1 − e^{At})` the right-hand side is one.
- `m` is the smallest concave majorant on `[0, ∞)` of the function that is `r(1 − log r)` on
  `[0, 1]` and zero for `r > 1`. The function with the value `r` for `r ≥ 1` is not concave, since
  its slope increases from `0` to `1` at `r = 1`.
- Masses other than one: if `f` solves the system with the constant `γ` and has the mass `q`, then
  `f/q` solves it with the constant `qγ`.

### 3.4 Classical solutions on a short time

**Definition** (`IsVlasovPoissonSolutionOn`). Let `S ⊆ ℝ` be an interval with more than one point. A
function `f ≥ 0` on `S × ℝ³ × ℝ³` is a classical solution on `S` if it is of class `C¹`, if for
each compact `J ⊆ S` the supports of `f(t, ·, ·)`, `t ∈ J`, are in one bounded set, and if

    ∂ₜf + v·∇ₓf + γ𝓔[ρ_f]·∇ᵥf = 0.

For `f₀` with compact support let `P_f(t)` be the supremum of `|v|` over the points of the supports
of `f(s, ·, ·)` with `0 ≤ s ≤ t`, and zero if these are empty.

Let `f₀ ≥ 0` be of class `C¹` with compact support on `ℝ³ × ℝ³`.

- **Representation** (`IsVlasovPoissonSolutionOn.eq_comp_flow`). Let `f` be a classical solution on
  `S ∋ 0` with the initial value `f₀`. The field `(v, γ𝓔[ρ_f](t, x))` has a flow `Φ` on `S` of class
  `C¹` in `(t, z)` that preserves volume, and `f(t, Φₜ(z)) = f₀(z)`.
- **Local existence** (`exists_isVlasovPoissonSolutionOn`). For some `T > 0` there is a classical
  solution on `[0, T]` with the initial value `f₀`. The time `T` may be chosen as a function of
  `γ`, `‖f₀‖₁`, `‖f₀‖_∞` and the radius of the velocities on the support of `f₀`.
- **Uniqueness** (`IsVlasovPoissonSolutionOn.eqOn`). Two classical solutions on `S ∋ 0` with the
  same initial value agree.
- **Continuation** (`exists_isVlasovPoissonSolutionOn_Ici`). Suppose that for each `T > 0` there is
  a constant `B` such that every classical solution `f` on an interval `[0, T′] ⊆ [0, T]` with the
  initial value `f₀` has `P_f(T′) ≤ B`. Then there is a classical solution on `[0, ∞)`.

For periodic deviations from a homogeneous state the corresponding theorem is Theorem 4.5 of [RR],
with a proof that follows the case of the whole space.

*Proof route* ([RR], proof of Theorem 4.5). Define `f⁰(t) = f₀`, and let `fⁿ⁺¹ = f₀ ∘ (Φⁿ)⁻¹` with
the flow of the field of `ρ_{fⁿ}`. Each flow preserves volume, so the norms of `fⁿ` are those of
`f₀`. If the velocities on the support of `fⁿ` are at most `P`, then `‖ρ‖_∞ ≤ (4π/3)P³‖f₀‖_∞`, and
§3.1 bounds the force by `CP²`. So `Pₙ₊₁(t) ≤ P₀ + C∫₀ᵗ Pₙ²`, and on a short interval all `Pₙ` are
bounded by the solution of `P′ = CP²`. With §3.2 the derivatives satisfy
`‖∇ρₙ₊₁(t)‖_∞ ≤ C exp(C∫₀ᵗ (1 + log⁺ ‖∇ρₙ‖_∞))`, which bounds them uniformly in `n`. The flows are
then a Cauchy sequence by Grönwall's inequality, and the densities converge uniformly and in `L¹`.
The bound of the derivative in §3.2, applied to `ρₙ − ρₖ` with a small radius `r`, shows that
`D𝓔[ρₙ]` converges uniformly, so the limit is of class `C¹` by §2.2. For uniqueness on `S ∩ [0, ∞)`
with `f₀ ≠ 0` divide by the mass and apply §3.3. For `f₀ = 0` the representation gives `f = 0`. For
negative times `f(−t, x, −v)` is a classical solution on `−S`. For the continuation, the solution
can be extended from any time `t < T` by a time that depends only on `B` and `f₀`.

*Needs:* §§2.1, 2.2, 3.1–3.3; Mathlib `gronwallBound`; Tau Ceti
`TauCeti.IsFlowOn.measurePreserving`.

**Checks.**
- `γ = 0`: `f(t, x, v) = f₀(x − tv, v)` and `P_f` is constant.
- `f₀ = 0`: the solution is zero.
- The equation `P′ = CP²` has the solution `P₀/(1 − CP₀t)`, so this argument alone gives existence
  only for `t < 1/(CP₀)`.

### 3.5 Conserved quantities

Let `f` be a classical solution on `S ∋ 0` with the initial value `f₀`.

- **Volume and mass** (`IsVlasovPoissonSolutionOn.lintegral_comp`). `∫∫ G(f(t, x, v)) dx dv` is
  constant for each measurable `G : ℝ → [0, ∞]`.
- **Energy** (`IsVlasovPoissonSolutionOn.energy_eq`).
  `½∫∫ |v|²f dx dv + (γ/2)∫ |𝓔[ρ_f]|² dx` is constant.
- **Momentum and angular momentum** (`IsVlasovPoissonSolutionOn.momentum_eq`,
  `IsVlasovPoissonSolutionOn.angularMomentum_eq`). `∫∫ v f dx dv` and, for each skew-adjoint linear
  map `A`, `∫∫ ⟨Ax, v⟩f dx dv` are constant.
- **Centre of mass** (`IsVlasovPoissonSolutionOn.firstMoment_eq`).
  `∫∫ x f(t) dx dv = ∫∫ x f₀ dx dv + t∫∫ v f₀ dx dv`.

*Proof route.* The first statement is the preservation of volume in §3.4. The derivative of the
kinetic energy is `γ∫ 𝓔[ρ]·j dx`. By the symmetry of `N₃` and `∂ₜρ = −div j`, the derivative of
`½∫∫ N₃(x − y)ρ(x)ρ(y) dx dy` is `∫ ∇(N₃ ∗ ρ)·j dx = −∫ 𝓔[ρ]·j dx`. The identity of §3.1 gives the
form with the field energy. Momentum and angular momentum are as in §2.3, where the double integrals
converge absolutely by §3.1.

*Needs:* §§2.2, 2.3, 3.1, 3.4.

**Checks.**
- For a uniform ball of radius `r` and mass one the field energy `½∫ |𝓔|² dx` is `3/(20πr)`.
- The sign of `γ`: for `γ < 0` the energy is negative for data with small velocities and a fixed
  density, and for `γ > 0` it is the sum of two nonnegative terms.

## Layer 4: global classical solutions

Let `f` be a classical solution on `[0, T)` with the initial value `f₀ ≥ 0` of class `C¹` with
compact support, and `f₀ ≠ 0`. Let `P(t) = max(1, P_f(t))`. In this layer `C` is a constant that
depends on `γ` and `f₀`, and not on `t` or `T`.

### 4.1 Bounds from the energy

- **Interpolation** (`lintegral_density_rpow_le`). For measurable `g ≥ 0` on `ℝ³ × ℝ³`,
  `‖ρ_g‖_{5/3} ≤ c‖g‖_∞^{2/5}(∫∫ |v|²g dx dv)^{3/5}`, with `c = (4π/3)(4π/5)^{−3/5}`.
- **Kinetic energy** (`IsVlasovPoissonSolutionOn.kineticEnergy_le`). `∫∫ |v|²f dx dv ≤ C` and
  `‖ρ_f(t)‖_{5/3} ≤ C` on `[0, T)`, for both signs of `γ`.
- **The force** (`IsVlasovPoissonSolutionOn.norm_force_le`). `‖γ𝓔[ρ_f(t)]‖_∞ ≤ CP(t)^{4/3}`.

*Proof route.* For fixed `x` and given `k = ∫ |v|²g dv` and bound `‖g‖_∞`, the density `∫ g dv` is
largest if `g = ‖g‖_∞` on a ball, which gives `ρ_g ≤ c‖g‖_∞^{2/5}k^{3/5}`. Take the power `5/3` and
integrate. For `γ ≥ 0` the kinetic energy is at most the energy. For `γ < 0` let
`k = ∫∫ |v|²f dx dv`. By §3.1 the field energy is at most
`C‖ρ‖₁^{7/6}‖ρ‖_{5/3}^{5/6} ≤ C‖ρ‖₁^{7/6}‖f₀‖_∞^{1/3}k^{1/2}`. The conservation of energy gives
`k ≤ C + Ck^{1/2}`, which bounds `k`. The bound of the force is §3.1 with `‖ρ‖_∞ ≤ CP³`.

*Needs:* §§3.1, 3.4, 3.5.

**Checks.**
- Equality in the interpolation: for `g` the indicator of `{|x| ≤ 1, |v| ≤ 1}`, `ρ_g = 4π/3` and
  `∫ |v|²g dv = 4π/5` on the unit ball.
- The bound of `f` is needed for `γ < 0`: mass one at rest in a ball of radius `r` has the potential
  energy `γ·3/(20πr)`, which is not bounded below as `r → 0`.
- The exponent of `P` is `3·(4/9) = 4/3`. The first bound of §3.1 would give `P²`.

### 4.2 The change of the velocity on a short interval

- **Three regions** (`IsVlasovPoissonSolutionOn.integral_norm_force_le`). There are constants `C`
  and `c > 0` that depend on `γ` and `f₀` with the following property. Let `0 < t < T`,
  `1 ≤ p ≤ P(t)`, `r > 0` and `0 < Δ ≤ min(t, cpP(t)^{−4/3})`. For every trajectory `(X, V)` of the
  flow that starts in the support of `f₀`,

      ∫_{t−Δ}^t |γ𝓔[ρ_f](s, X(s))| ds ≤ C(p^{4/3} + r(1 + log(P(t)/p)) + 1/(rΔ))Δ.

*Proof route* ([RR], proof of Theorem 6.1, which follows Schaeffer [S]). The integral is at most
`C∫_{t−Δ}^t ∫∫ f(s, x, v)|x − X(s)|⁻² dx dv ds`. Let `D(s, v) = min(|v|, |v − V(s)|)`, and divide
the domain into the three sets

- `M₁`, where `D ≤ p`;
- `M₂`, where `D > p` and `|x − X(s)| ≤ rD⁻³`;
- `M₃`, where `D > p` and `|x − X(s)| > rD⁻³`.

On `M₁` the density of the velocities with `D ≤ p` is bounded by `Cp³`, and its norm in `L^{5/3}` is
bounded by §4.1. The second bound of §3.1 gives `Cp^{4/3}Δ`. On `M₂` integrate first over `x`, which
gives `4πrD⁻³`, and then over `p < D` and `|v| ≤ P(t)`, which gives `Cr(1 + log(P(t)/p))Δ`. On `M₃`
use the preservation of volume to write the integral over the points `z = (x, v)` at time `t`, and
let `(X(s, z), V(s, z))` be the trajectory with this value at time `t`. By §4.1 and the choice of
`Δ`, a velocity changes by at most `p/5` on `[t − Δ, t]`, if `c` is small. Let
`d(s) = X(s, z) − X(s)`, and let `|d|` be smallest at `s₀`. If the trajectory of `z` is in `M₃` at
some time, then `|d′|` is between `3/5` and `7/5` of its value at that time, and so
`|d(s)| ≥ ⅓|d′(s₀)||s − s₀|` on the whole interval. With `w = |v − V(t)|` and `n = min(|v|, w)`, the
integral of `|d(s)|⁻²` over the times in `M₃` is at most the integral of
`C min((w|s − s₀|)⁻², (n³/r)²)`, which is at most `Cn³/(rw) ≤ C|v|²/r`. The integral of this
against `f(t, z)` is at most `C/r` by §4.1.

*Needs:* §§3.1, 3.4, 4.1.

**Checks.**
- `∫_ℝ min((aτ)⁻², b⁻²) dτ = 4/(ab)` for `a, b > 0`, which is used with `a` proportional to `w` and
  `b` to `r/n³`.
- The integral over the velocities is `∫_{p < |v| ≤ q} |v|⁻³ dv = 4π log(q/p)`. With `D⁻²` in the
  definition of `M₂` and `M₃` it would be `4π(q − p)`, which is not small compared to `P(t)`.
- With the force bound of §4.1 alone, the change of the velocity is `CP^{4/3}Δ`.

### 4.3 Global existence

- **The velocity support** (`IsVlasovPoissonSolutionOn.velocityRadius_le`). For each `δ > 0` there
  is a constant `C_δ` that depends on `δ`, `γ` and `f₀` such that `P(t) ≤ C_δ(1 + t)^{33/17 + δ}`
  for `0 ≤ t < T`.
- **Global classical solutions** (`existsUnique_isVlasovPoissonSolutionOn`). Let `γ ∈ ℝ` and let
  `f₀ ≥ 0` be of class `C¹` with compact support on `ℝ³ × ℝ³`. There is exactly one classical
  solution on `ℝ` with the initial value `f₀`, and its restriction is the only one on `[0, ∞)` ([P],
  [S]; [LP] has another proof, for data with finite moments).

For periodic deviations from a homogeneous state Theorem 6.1 of [RR] has the exponent `2 + δ`, by
the same division into three regions. The exponent `33/17` comes from the parameters in the route,
and is not claimed to be optimal: for the growth of the solutions in the whole space see also [Ho].
The Cauchy problem for the Vlasov–Poisson system is also treated in the book [Gl].

*Proof route.* In §4.2 put `p = P^{4/11}`, `r = P^{16/33}` and `Δ = cpP^{−4/3}` with `P = P(t)`. The
three terms are then `P^{16/33}`, `P^{16/33}(1 + log P)` and `CP^{16/33}`. So for `κ > 16/33` the
velocity changes by at most `CP(t)^κ Δ` on an interval of length `Δ` that ends at `t`, if `Δ ≤ t`.
Since `P` is nondecreasing, the admissible length at an earlier time is not smaller, and finitely
many intervals cover `[0, t]` up to a first piece that is shorter than the admissible length. On
this piece the force bound of §4.1 gives a change of at most `CP(t)^{4/11}`. Together
`P(t) ≤ C + CP(t)^{4/11} + CtP(t)^κ`, hence `P(t) ≤ C(1 + t)^{1/(1 − κ)}`, and
`1/(1 − 16/33) = 33/17`. The continuation theorem of §3.4 gives the solution on `[0, ∞)`, and
`f(−t, x, −v)` gives the negative times. Uniqueness is §3.4.

*Needs:* §§3.4, 4.1, 4.2.

**Checks.**
- The exponents: `(4/3)(4/11) = 16/33` and `4/3 − 4/11 − 16/33 = 16/33`.
- `γ = 0`: `P` is constant.
- The condition `κ < 1` is what the argument needs. With the force bound of §4.1 alone `κ = 4/3`,
  and the inequality `P ≤ C + CtP^{4/3}` does not bound `P` for large `t`.

## Layer 5: particle approximation of the Vlasov–Poisson system

Let `f₀ ≥ 0` be of class `C¹` with compact support and `∫∫ f₀ dx dv = 1`, let `f` be the solution of
§4.3, and let `Φ` be its flow. Let `μₜ` be the measure with the density `f(t, ·, ·)`.

### 5.1 The softened force

**Definition** (`softenedCoulombKernel`). For `ε > 0`,
`K₃^ε(x) = x/(4π(|x|² + ε²)^{3/2})`, which is `−∇` of `1/(4π(|x|² + ε²)^{1/2})`.

- **Regularity** (`softenedCoulombKernel_neg`, `contDiff_softenedCoulombKernel`). `K₃^ε` is odd and
  smooth.
- **Lipschitz constant** (`lipschitzWith_softenedCoulombKernel`). `K₃^ε` is Lipschitz with the
  constant `1/(4πε³)`.
- **Error** (`norm_softenedField_sub_le`). For `ρ ≥ 0` integrable and bounded,
  `‖K₃^ε ∗ ρ − K₃ ∗ ρ‖_∞ ≤ 2ε‖ρ‖_∞`.

With these, Layers 1 and 2 apply to the force `γK₃^ε` for each `ε > 0`: there is a flow `Φ^ε` for
`μ₀` on `ℝ`, it preserves volume, and it conserves momentum, energy and angular momentum.

*Proof route.* With `s = (|x|² + ε²)^{1/2}` the derivative of `K₃^ε` has the eigenvalues
`(4π)⁻¹s⁻³`, twice, and `(4π)⁻¹s⁻³(1 − 3|x|²/s²)`, and both are at most `(4πε³)⁻¹` in absolute
value. The error is at most `‖ρ‖_∞∫ |K₃^ε − K₃| dx = ε‖ρ‖_∞∫₀^∞ (1 − u³(1 + u²)^{−3/2}) du`. The
function `(1 + u²)^{1/2} + (1 + u²)^{−1/2}` has the derivative `u³(1 + u²)^{−3/2}`, so the integral
is `2`.

*Needs:* §§2.1, 2.3, 3.1.

**Checks.**
- The Lipschitz constant is the best one: it is attained by the derivative at `x = 0`.
- `K₃^ε(0) = 0`, so the term `j = i` in the particle system vanishes.
- For `ε → 0` and fixed `x ≠ 0`, `K₃^ε(x) → K₃(x)`, and the convergence is not uniform near zero.

### 5.2 Removal of the softening

- **Rate** (`exists_norm_softenedFlow_sub_le`). For each `T > 0` there are `C`, `ε₀ > 0` and
  `θ ∈ (0, 1)` such that `‖Φₜ^ε(z) − Φₜ(z)‖ ≤ Cε^θ` for all `0 < ε ≤ ε₀`, `0 ≤ t ≤ T` and
  `z ∈ ℝ³ × ℝ³`. Hence `W₁((Φₜ^ε)_#μ₀, μₜ) ≤ Cε^θ`.

This is an adaptation of Proposition 4.6 of [Laz]. There the charges are smeared out over a ball of
radius `r`, and `W₂` of the two solutions is at most `r e^{Ct(|log r|^{1/2} + 1)}`. Here the force
is softened, and the flows are compared in the supremum norm.

*Proof route.* Let `η(t)` be the supremum of `‖Φₛ^ε(z) − Φₛ(z)‖` over `z` and `0 ≤ s ≤ t`. As long
as `η ≤ 1`, the velocities on the support of `f₀ ∘ (Φₜ^ε)⁻¹` are at most `P(T) + 1`, so its density
`ρ^ε` is bounded by `M = (4π/3)(P(T) + 1)³‖f₀‖_∞`. The difference of the forces along the two flows
is at most `|γ|` times the sum of

- `‖K₃^ε ∗ ρ^ε − K₃ ∗ ρ^ε‖_∞ ≤ 2Mε`;
- `|𝓔[ρ^ε](X^ε) − 𝓔[ρ^ε](X)| ≤ C(1 + M)m(η)`, by §3.2;
- `|𝓔[ρ^ε](X) − 𝓔[ρ](X)| ≤ ∫ |K₃(X − X^ε(ζ)) − K₃(X − X(ζ))| dμ₀(ζ) ≤ C(1 + M)m(η)`.

In the last item the points `X^ε(ζ)` and `X(ζ)` have a distance at most `η`, and both have a law
with a density that is at most `M`. Divide the integral at `|X − X(ζ)| = 2η` and argue as in §3.2.
So `η(t) ≤ 2|γ|Mεt + A∫₀ᵗ m(η)`, and Osgood's lemma bounds `η` by a power of `ε` on `[0, T]`. For
small `ε` this bound is less than one, so the condition `η ≤ 1` holds on the whole interval.

*Needs:* §§2.1, 3.2, 4.3, 5.1; Tau Ceti `TauCeti.bihari`.

**Checks.**
- `γ = 0`: the two flows agree.
- Constants that do not depend on `ε` are possible only because the bound of the density does not
  use the Lipschitz constant of `K₃^ε`. With Grönwall's inequality and the constant `1/(4πε³)` in
  place of §3.2, the factor would be `exp(CT/ε³)`, which is not compensated by the error `2Mε`.

### 5.3 The limit of large particle number

For `N` initial values `(xᵢ, vᵢ)` with the empirical measure `μ₀ᴺ`, and `ε > 0`, let `μₜ^{N,ε}` be
the empirical measure at time `t` of the solution of

    xᵢ′ = vᵢ,    vᵢ′ = (γ/N) ∑ⱼ K₃^ε(xᵢ − xⱼ).

- **Estimate** (`wassersteinEDist_softenedParticle_le`). With `C`, `ε₀` and `θ` of §5.2 and
  `L = |γ|/(4πε³)`, for `0 ≤ t ≤ T` and `0 < ε ≤ ε₀`,

      W₁(μₜ^{N,ε}, μₜ) ≤ e^{(max(1, L) + L)t} W₁(μ₀ᴺ, μ₀) + Cε^θ.

- **Convergence** (`tendsto_wassersteinEDist_softenedParticle`). Let `wᴺ = W₁(μ₀ᴺ, μ₀) → 0`, and let
  `ε_N → 0` with `ε_N³ log(1/wᴺ) → ∞`. Then `sup_{0 ≤ t ≤ T} W₁(μₜ^{N,ε_N}, μₜ) → 0` for each `T`.
- **Choice of the lengths.** For every sequence of initial values with `wᴺ → 0` there is a sequence
  `ε_N → 0` with `ε_N³ log(1/wᴺ) → ∞`.
- **Propagation of chaos** (`exists_tendsto_marginal_softenedParticle`). There is a sequence
  `ε_N → 0`, which depends on `f₀`, such that for independent initial values of law `μ₀` the law at
  time `t` of the first `k` particles converges weakly to `μₜ^{⊗k}`, for each `k` and each `t ≥ 0`.

The corresponding result for smeared charges is Proposition 3.2 of [Laz], in `W₂` and with a radius
that is a power of the initial distance. The condition on `ε_N` above is more restrictive, and it
follows from Dobrushin's estimate alone.

*Proof route.* The empirical measure is the solution of the mean-field equation of `γK₃^ε` by §1.4.
Dobrushin's estimate compares it with `(Φₜ^ε)_#μ₀`, and §5.2 compares this with `μₜ`. In the second
statement the logarithm of the first term is at most `T + |γ|T/(2πε_N³) − log(1/wᴺ)`, which tends to
`−∞`. For the lengths take `ε_N = (log(1/wᴺ))^{−1/6}` for large `N`; here `wᴺ > 0`, since `μ₀` has a
density. For the last statement choose `ε_N → 0` such that `exp(N′/ε_N³)` times the expectation of
`wᴺ` tends to zero for a sequence `N′ → ∞`, and conclude as in §1.5.

*Needs:* §§1.3–1.5, 5.1, 5.2; CoulombAndRieszGases §2.2; Tau Ceti
`TauCeti.wassersteinEDist_triangle`.

**Checks.**
- `L₁ + L₂ = 2L = |γ|/(2πε³)` if `L ≥ 1`.
- `ε_N = (log(1/wᴺ))^{−1/6}` gives `ε_N³ log(1/wᴺ) = (log(1/wᴺ))^{1/2} → ∞`.
- The order of the limits matters: for fixed `N ≥ 2` and `γ < 0` the particles without softening may
  collide in a finite time, for example two particles that start at rest. The theorem makes no
  statement about `ε → 0` at fixed `N`.

## Downstream consumers

- Stability of equilibria of the Vlasov–Poisson system by energy and Casimir functionals, which
  needs the conservation of both along a global solution.
- The linearized equation at a homogeneous state and Landau damping, which need the nonlinear
  equation and its solutions as the object that is linearized.
- Statements in physics libraries about collisionless plasmas and self-gravitating systems, which
  need existence, uniqueness and conservation laws for the equation they start from.
- Numerical particle methods, whose softening is the one of Layer 5.

## Scope and ownership

This roadmap owns the nonlinear mean-field equation of a pair kernel and its flow, Dobrushin's
estimate, the mean-field limit and propagation of chaos for deterministic particle systems, the
Vlasov equation with its conservation laws, and the Vlasov–Poisson system in `ℝ³`. It does not own
the following.

- Linear continuity equations, flows of given fields and Liouville's formula are FlowMatching,
  Layer 1, and OptimalTransport §8.7, as is the Wasserstein distance (OptimalTransport, Layer 3).
  For Liouville's formula and the flows of log-Lipschitz fields Tau Ceti's `Dynamics/Flow` is used.
- Equilibrium measures, Gibbs measures and their limits for Coulomb and Riesz interactions, and the
  theorem that connects empirical measures and marginals, are CoulombAndRieszGases.
- Potential theory of the Newtonian kernel is Tau Ceti's `Analysis/PDE/FundamentalSolution`, and
  Gauss's law and the field of radial densities are NewtonianPotentialAndKelvinTransform, Layer 4.
  The estimates of §§3.1 and 3.2 are for the gradient, in the norms that the kinetic equation uses.
- Solutions of the Euler equations with bounded vorticity are IncompressibleFluids §6.5, and the
  log-Lipschitz bound of the planar Biot–Savart kernel is §6.2 there. §§3.2 and 3.3 are the
  counterparts for the Coulomb kernel in `ℝ³` and for an equation of second order.
- Collisions: HardSphereDynamicsAndKineticLimits for the Boltzmann equation and its derivation, and
  KineticHypocoercivity for the return to equilibrium.

Not treated: Landau damping and other large-time asymptotics; periodic domains and neutralizing
backgrounds; the Vlasov–Maxwell system; collision operators; dimensions other than three for the
Coulomb force; particle systems with noise; and the particle approximation with a softening that is
a power of `N`, for which see [Laz] and [LzP], and [HJ] for forces with a weaker singularity.

## Exact supplier contracts

### From Mathlib

- `ODE_solution_unique_of_mem_Icc_right`, `gronwallBound` (§§1.1, 1.3, 3.4).
- `HasStrictFDerivAt.to_localInverse` (§2.2), `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`
  (§3.1).
- `hasFDerivAt_integral_of_dominated_of_fderiv_le`,
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
  `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` (§§2.2, 2.3).
- `ConcaveOn.le_map_integral` (§3.3), `ProbabilityTheory.strong_law_Lp` (§1.5),
  `HasCompactSupport.contDiff_convolution_right` (§3.2).

### From Tau Ceti

- `MeasureTheory/OptimalTransport/Wasserstein/Basic`: `TauCeti.wassersteinEDist`,
  `TauCeti.HasFiniteMoment`, `TauCeti.wassersteinEDist_triangle` (§§1.1–1.5, 3.3, 5.3).
- `MeasureTheory/OptimalTransport/Wasserstein/KantorovichRubinstein`: the integral of a Lipschitz
  function, `TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one` (§1.1).
- `MeasureTheory/OptimalTransport/Wasserstein/Pushforward`: the distance of two pushforwards,
  `TauCeti.wassersteinEDist_map_le_eLpNorm` (§§1.3, 3.3).
- `MeasureTheory/OptimalTransport/Wasserstein/Empirical`: almost sure convergence of empirical
  measures, `TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae` (§1.4).
  `Probability/Process/EmpiricalMeasure`: `TauCeti.Probability.empiricalMeasure`,
  `TauCeti.Probability.empiricalMeasureOfFintype` (§§1.4, 5.3).
- `Dynamics/Flow/TimeDependent`: the flow of a time-dependent Lipschitz field,
  `TauCeti.timeDependentFlow` (§1.1).
- `Dynamics/Flow/Interval`: the flow of a `C¹` field is of class `C¹` in space, with the linearized
  equation, `TauCeti.IsFlowOn.differentiable`, `TauCeti.IsFlowOn.hasDerivWithinAt_fderiv`,
  `TauCeti.IsFlowOn.continuousOn_fderiv` (§2.2).
- `Dynamics/Flow/Volume`: Liouville's formula, `TauCeti.IsFlowOn.det_fderiv` (§2.2), and the
  preservation of volume, `TauCeti.IsFlowOn.measurePreserving` (§§2.1, 3.4).
  `MeasureTheory/Measure/UniformLimit`: `MeasureTheory.MeasurePreserving.of_tendstoUniformly`
  (§2.1).
- `MeasureTheory/OptimalTransport/ContinuityEquation/Basic`, `…/Flow` and `…/Endpoint`:
  `TauCeti.IsContinuityEquation`, `TauCeti.IsFlowOn.isContinuityEquation_map` and the identity with
  end-point terms, `TauCeti.IsContinuityEquation.intervalIntegral_integral_fderiv_eq_sub`
  (§§1.2, 3.3).
- `MeasureTheory/OptimalTransport/Wasserstein`: an optimal coupling,
  `TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist_of_ne_top` (§3.3).
- `Topology/MetricSpace/LogLipschitz`: `TauCeti.LogLipschitzWith` (§3.2).
  `Dynamics/Flow/LogLipschitz`: `TauCeti.exists_isFlowOn_of_logLipschitzWith`,
  `TauCeti.IsFlowOn.eqOn_of_logLipschitzWith` (§3.3),
  `TauCeti.IsFlowOn.tendstoUniformlyOn_of_logLipschitzWith` (§§2.1, 3.3).
- `Analysis/Calculus/BumpFunction/LogLipschitz`: mollification of log-Lipschitz fields,
  `TauCeti.lipschitzWith_normed_convolution_of_logLipschitzWith`,
  `TauCeti.dist_normed_convolution_le_of_logLipschitzWith` (§3.3).
- `Analysis/ODE/Gronwall/Bihari`: Osgood's lemma, `TauCeti.bihari` (§§3.3, 5.2).
- `Analysis/PDE/FundamentalSolution/Euclidean/Basic` and `…/Potential`: the Newtonian kernel
  `TauCeti.newtonianKernel`, its derivative `TauCeti.hasFDerivAt_newtonianKernel`, and the potential
  of a smooth density with compact support, `TauCeti.laplacian_newtonianKernel_convolution`
  (§§3.1, 3.2), `TauCeti.norm_newtonianKernel_convolution_le` and
  `TauCeti.norm_fderiv_newtonianKernel_convolution_le` (§3.1).

### From other roadmaps

- FlowMatching §1.4: a weakly continuous solution of the continuity equation of a field that is
  continuous in time and Lipschitz in space is the pushforward of its initial value by the flow
  (§1.2).
- CoulombAndRieszGases §2.2: for exchangeable laws on `E^N`, with `E` Polish, convergence in
  probability of the empirical measures to a deterministic measure implies weak convergence of the
  marginals to its powers (§§1.5, 5.3).

## Prior formalization

- J. K. Miller,
  [Vlasov_Meanfield_Formalization](https://github.com/Hydrodynamical/Vlasov_Meanfield_Formalization)
  at commit `16d4353` (Lean 4, Apache 2.0; described in [M]), proves without `sorry` well-posedness
  of the Vlasov equation with a Lipschitz gradient force on Euclidean space for data with a finite
  first moment, Dobrushin's estimate and the mean-field limit, with its own definitions of `W₁`, by
  duality and by couplings, and the theorem that they agree. It also proves, for `W` of class `C²`
  and on a short time interval, that weak solutions with a regular force field are given by the
  flow. This overlaps with §§1.1–1.4 and 2.1. The targets here are for a general kernel on a normed
  space, for both directions of time, and use the Wasserstein distance and the continuity equation
  of Tau Ceti.
- J. Bedrossian, *LandauDamping-Public* (Lean 4; described in [B]), proves nonlinear Landau damping
  for the Vlasov–Poisson equations on the torus. This subject is not treated here.
- lean-plasma (B. Braams, Lean 4, Apache 2.0) proves without `sorry` that the flow of a field with
  divergence zero preserves volume (`Alpha/Mathematics/ForMathlib/VolumePreservingFlow`), Poisson's
  equation for the Newtonian potential of a Schwartz function
  (`Alpha/Mathematics/ForMathlib/NewtonPotential`), that given solutions of the Vlasov equation are
  transported by the flow (`Alpha/KineticTheory/KineticEquation/PhaseFlow`), and the conservation of
  energy for given classical solutions of the periodic Vlasov–Poisson system
  (`Alpha/Plasma/KineticEquation/PeriodicEnergy`). It has no existence theorem.

## References

- [B] J. Bedrossian, *Formalization of Landau damping in the Vlasov–Poisson equations in Lean*,
  arXiv:2609.16801 (2026).
- [CISS] G. Crippa, M. Inversi, C. Saffirio and G. Stefani, *Existence and stability of weak
  solutions of the Vlasov–Poisson system in localized Yudovich spaces*, arXiv:2306.00523v1 (2023).
- [D] R. L. Dobrushin, *Vlasov equations*, Functional Analysis and Its Applications 13 (1979),
  115–123.
- [G] F. Golse, *On the dynamics of large particle systems in the mean field limit*,
  arXiv:1301.5494v1 (2013). The numbers are those of this version.
- [Gl] R. T. Glassey, *The Cauchy Problem in Kinetic Theory*, Society for Industrial and Applied
  Mathematics, 1996.
- [HJ] M. Hauray and P.-E. Jabin, *Propagation of chaos for particles approximations of Vlasov
  equations with singular forces*, arXiv:1107.3821.
- [HM] T. Holding and E. Miot, *Uniqueness and stability for the Vlasov–Poisson system with spatial
  density in Orlicz spaces*, arXiv:1703.03046v1 (2017).
- [Ho] E. Horst, *On the asymptotic growth of the solutions of the Vlasov–Poisson system*, Math.
  Methods Appl. Sci. 16 (1993), 75–85.
- [L] G. Loeper, *Uniqueness of the solution to the Vlasov–Poisson system with bounded density*,
  J. Math. Pures Appl. (9) 86 (2006), 68–79; arXiv:math/0504140.
- [Laz] D. Lazarovici, *The Vlasov–Poisson dynamics as the mean field limit of extended charges*,
  arXiv:1502.07047v3 (2015).
- [LzP] D. Lazarovici and P. Pickl, *A mean field limit for the Vlasov–Poisson system*, Arch.
  Ration. Mech. Anal. 225 (2017), 1201–1231; arXiv:1502.04608.
- [LP] P.-L. Lions and B. Perthame, *Propagation of moments and regularity for the 3-dimensional
  Vlasov–Poisson system*, Invent. Math. 105 (1991), 415–430.
- [M] J. K. Miller, *A formalization of the mean-field derivation of the Vlasov equation*,
  arXiv:2607.08986 (2026).
- [P] K. Pfaffelmoser, *Global classical solutions of the Vlasov–Poisson system in three dimensions
  for general initial data*, J. Differential Equations 95 (1992), 281–303.
- [RR] G. Rein and A. D. Rendall, *Global existence of classical solutions to the Vlasov–Poisson
  system in a three-dimensional, cosmological setting*, arXiv:gr-qc/9306021 (1993).
- [S] J. Schaeffer, *Global existence of smooth solutions to the Vlasov–Poisson system in three
  dimensions*, Comm. Partial Differential Equations 16 (1991), 1313–1335.
