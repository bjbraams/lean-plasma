# Review of the nine TauCeti proposals

28 December 2026

All nine contain mathematics worth developing in TauCeti. I would prepare **eight new roadmaps
and one amendment**. The principal decisions concern which results are new, which hypotheses
make the statements true, and where the development should stop.

- **Submit Hermite expansions first.** The collision proposal needs its basis and Fourier
  normalization. Linear flows and quadratic functionals can proceed independently after small
  revisions. The half-plane proposal also looks close once the scope of the count is explicit.
- **Amend the existing tempered-distributions roadmap** with §§2.4–2.8. The proposed full files
  include substantial work already accepted and in part implemented.
- **Revise the statements before submitting** the transport, fast-phase and potential-well
  proposals. The main risks are conservation with sources, degenerate turning points and
  divergent periods. None requires abandoning the underlying mathematical programme.
- **Stage the collision proposal last.** Its classification and entropy results have a good
  case on their own. The spectral and response results require more work on domains and
  harmonic subspaces.

## Basis of the review

I used the [roadmap review criteria][criteria] and [writing guidance][writing]. The README
specifies the mathematics. I compared it with the suggested declarations and metadata, using
the notes for provenance and unresolved questions. The assessments below distinguish existing
Lean declarations, accepted specifications and pending proposals. A roadmap can reserve a
theorem without supplying a proof.

I searched the local [Mathlib v4.37.1][mathlib] and [TauCeti v4.37.0][pinned] sources and
checked newer [TauCeti main][tau] at `889d196cf3a` and the active and completed
[roadmaps][maps] at `974480aa8d8`. I screened titles and descriptions of 480 open roadmap
pull requests through the GitHub API and inspected selected proposed README changes, including
the regular Sturm–Liouville, transform and polynomial stability proposals. An absence below
means no matching statement was found in that search. It does not rule out a differently
named lemma or an unadvertised result inside a pending proposal. I also checked open
Mathlib PR titles by subject and read the descriptions of the four matches cited below.
These are proposals, and their interfaces can still change.

The upstream roadmap checkout pins Lean 4.37.0-rc1, Mathlib `9a422c5` and TauCeti `f98bd9c`.
Results on main may need a later pin. I ran `lake env lean` on all nine `Suggested.lean`
files under the lean-plasma pins. All nine elaborated. Their only warnings were the 211
existing declarations using `sorry`. These checks establish that Lean accepts the proposed
interfaces here. They leave the proofs, the upstream roadmap build and the references in
the cited books unverified. Section numbers refer to the proposal under review unless
another source is named.

All nine topic codes are reasonable. The upstream `core` key depends on what the roadmap
builds. I support it for the eight analysis, dynamics and geometry developments. For the
combined collision proposal I would revisit it as explained below. Standard mathematical terms
such as Maxwellian, action, flux and entropy aid discovery. Define them by formulas, keep the
theorems independent of a particular plasma model, and put the physical interpretation in
examples and downstream uses.

One naming choice affects two proposals. Both wells and moving domains use `levelIntegral`.
The first integrates a power over a strict sublevel set against an arbitrary measure.
The second integrates over a fibre with Hausdorff measure and the inverse gradient weight.
Their prototype namespaces keep them distinct. Preserve separate namespaces in TauCeti
and consider `sublevelPowerIntegral` for the first. Coarea relates them on a regular shell,
but the measure formulation for wells also handles atoms and critical levels.

[criteria]: https://github.com/TauCetiProject/TauCetiRoadmap/blob/974480aa8d8/CONTRIBUTING.md
[writing]: https://github.com/TauCetiProject/TauCetiRoadmap#writing-a-roadmap
[mathlib]: https://github.com/leanprover-community/mathlib4/tree/v4.37.1/Mathlib
[pinned]: https://github.com/TauCetiProject/TauCeti/tree/v4.37.0/TauCeti
[tau]: https://github.com/TauCetiProject/TauCeti/tree/889d196cf3a/TauCeti
[maps]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/974480aa8d8

## CollisionInvariantsHTheoremLinearTransport

[Specification](Roadmaps/CollisionInvariantsHTheoremLinearTransport/README.md)

**Revise and stage (math.AP).** The strongest first contribution is Layers 1–3 with the
nullspace results of §§4.1–4.2. The almost-everywhere rigidity lemma, arbitrary connected
interaction relation, unequal masses, measurable additive invariants and classification of
nonnegative integrable products make this much more than a calculation for a gas. Keep the
division-ring statement of §1.1 and the distinction between almost all pairs and all pairs.
Dimension at least two matters. In one dimension every scalar increment is parallel to a
nonzero displacement.

- In §6.4 the products `g(|v|)Y(v)` with variable `Y` of degree `l` do **not** form a
  subspace. For cutoff Maxwell molecules take two independent trace-free quadratics
  `Y₁,Y₂`. Both `Y₁` and `|v|²Y₂` are in the form domain and orthogonal to the invariants.
  Their sum has angular coefficients in ratio `1:r²`, impossible for a single product.
  Use the closed span, or a sum over a fixed basis with independent radial coefficients.
  Prove the angular projection preserves the form domain and splits the form. Define rotation
  there via its action on the finite angular factor so it needs no radial derivative.
- Distinguish a lower bound from a usable form domain. In §§4.4–4.5 the extended-valued
  inequalities in Lean make sense even with infinite production. In §6.4 take `Φ = 1` and
  `b = ∞` everywhere. The hard-potential lower bounds hold, yet §4.4 forces infinite energy
  for every nonzero vector orthogonal to the invariants. Require finite energy on the
  desired test modes for nontrivial trial bounds. For Maxwell molecules specify a **positive**
  finite angular moment when using its reciprocal. The zero kernel has finite moment too.
  For general mean and temperature the equality modes of §4.4 use `√β (v − u)`.
- Give §4.6 a precise operator domain. §4.1 specifies a finite-energy space. To pass to
  the associated self-adjoint operator, establish density for the kernels used and specify
  the vectors whose form pairing is represented by an element of the underlying Hilbert
  space. For the Boltzmann part the lower bounds in §4.5 alone do not ensure density,
  as the infinite-kernel example shows. For the no-gap argument in §4.6 take a nonzero
  compactly supported bump and split the Gaussian convolution into near and far regions
  to justify the two anisotropic estimates.
- Separate the variational principle and commutants in Layers 5–6 from the gas application.
  In `inner_response_flip` derive coercivity of the flip. In `inner_response_add_le` and
  `isGreatest_inner_response` derive it for the sum from `M x x = 0`. These extra proof
  arguments express no additional restrictions. State `c > 0` in the §5.1 norm estimate.
  The abstract part fits core analysis. For a single roadmap ending with gas transport
  coefficients I would omit `core`, following `HardSphereDynamicsAndKineticLimits`.
  Keeping it is defensible for a separate PDE analysis proposal, as in
  `FluidMechanicsAndKineticTheoryDictionary`.

The new comparison in §4.5 has the right constant for smooth inputs. Average the squared
great-circle derivative over unit tangent directions to obtain `|∇ₛH|²/(d−1)`. The form
prefactors contribute `(1/4)/(1/2)` and the relative velocity contributes `1/4`, giving
`1/(8(d−1))`. State the intermediate lemma for the restricted weight `Φ ≤ α`. For weak
gradients justify slicing for almost every centre and radius and approximation on the
sphere before applying this calculation.

**Reuse.** Mathlib's `LinearMap.exists_mem_center_apply_eq_smul_of_forall_notLinearIndependent`
requires linearity, precisely what §1.1 avoids assuming. TauCeti's `totalMomentum_contactScatter`
and `kineticEnergy_contactScatter` concern configurations. By `HardSphere.maxwellian_apply`
the proposed density is `ρ * TauCeti.HardSphere.maxwellian (m * β) u v`. Reuse its integral
and the equal-mass `maxwellian_scatter_mul`. The hard-sphere roadmap explicitly
leaves the converse and H-theorem open. The merged fluid dictionary §§6.1–6.8 already specifies
one-species kernels, the angular moment, linearization and covariance. Give specialization
identities with those normalizations. `KineticHypocoercivity` consumes a gap. I found no
competing general mixture classification. For §§5.1 and 5.4 use Mathlib's
`IsCoercive.continuousLinearEquivOfBilin` with TauCeti's
`ContinuousLinearMap.norm_ringInverse_apply_le_of_coercive` and
`exists_mem_sub_mem_orthogonal_of_coercive` in `Analysis/InnerProductSpace/Coercive`.
The skew variational formula and harmonic reduction remain valuable targets.

## FastPhasesAndAdiabaticInvariants

[Specification](Roadmaps/FastPhasesAndAdiabaticInvariants/README.md)

**Recommend after focused revisions (math.DS).** The strongest reason for a separate roadmap
is §1.2. It estimates invariant observables for a circle action even at fixed points, where
there may be no regular angle coordinate. The mean-zero primitive and Gronwall argument work
directly on orbits. This makes Layer 5 a meaningful application in dimension three. Keep the
cross product there and retain the arbitrary finite-dimensional spaces in the main estimate.
The Hamiltonian argument in Layer 4 starts in action–angle coordinates. It does not construct
those coordinates for a family of wells.

- Correct the reflection claim in README §5.2. Equality of the energy with `μ|B|` gives
  `u = 0`. Reversal at a time of contact follows if `μ b · ∇|B| ≠ 0` there. For a constant
  nonzero field and initially perpendicular velocity the averaged position stays fixed,
  equality holds forever and there is no reversal. This affects the prose target only.
- In §2.2 the proposed proof for `N = 0` invokes §1.1 with mismatched data. The comparison
  curve solves the equation with `F(ε, ·)` and has a shifted initial value. First compare
  it with the solution for `F(0, ·)` starting at `x(0)`. The initial discrepancy is
  `O(ε)` and the velocity discrepancy at the same point is `O(ε²)`. Gronwall and a compact
  neighbourhood of the comparison curve give the required continuation and allow §1.1.
  Alternatively restrict the estimate to positive orders.
- In §4.3 keep `t ≥ 0` as in Lean, since the nonnegative remainder uses an oriented
  integral. The instantaneous action is already `TauCeti.oscillatorAction 1 (w t) (x t, x′ t)`
  by `Geometry/Symplectic/Hamiltonian/Oscillator/ActionAngle`. The variation estimate
  and the flat-endpoint asymptotics are the new results.
- Layer 3 is largely independent. Keep the time-dependent density formula if its role is
  explained, and make the four-dimensional determinant a worked example. Pending roadmap
  [#480](https://github.com/TauCetiProject/TauCetiRoadmap/pull/480) also treats Hamiltonian
  conservation and symplectic flows. The distinctive term here is the time derivative of
  the one-form. Avoid claiming general Noether theory.

**Reuse.** `PeriodicAveragingForODEs` explicitly excludes higher orders. TauCeti already has
`PeriodicAveraging.mean_eq_smul_integral` (precisely `phaseMean` at period `2π`) and
`PeriodicAveraging.centeredPrimitive`. Use these with Mathlib's
`dist_le_of_approx_trajectories_ODE_of_mem`. Coordinate §1.2 with §2.2 of the linear flows
draft. Both use the same orbit integral of time times a mean-zero observable. Share its
derivative identity, leaving smooth dependence and the error bound here.

## HalfPlaneZerosAndCauchyIntegrals

[Specification](Roadmaps/HalfPlaneZerosAndCauchyIntegrals/README.md)

**Recommend after a small revision (math.CV).** The substantial result is the passage from
boundary data to a multiplicity count, including what happens *at* a crossing. The Banach-valued
Cauchy integral, scalar holomorphic function and real profile enter at the right stages. Neither
positivity nor normalization of a particle density is needed. Retain the Gaussian equation in
§5.5 as an application of the displacement estimate. The exponentially small imaginary part
explains why a power expansion alone would miss the result.

- In §5.2 explicitly retain finiteness of the critical set in the “All levels” bullet and in
  §5.3's range and single-value corollaries. The Lean signatures for the count and supremum
  correctly carry `hfin`. The compact bump shows why the criterion needs it. Every exterior
  point is a local minimum. As the point approaches the right endpoint from outside, the
  positive integral tends to its endpoint value by dominated convergence. Thus for small
  positive κ whole intervals of exterior extrema pass the threshold, while §5.4 rules out
  any solution. Here `finitePartIntegral` is the ordinary absolutely convergent integral
  at critical points. Away from them its Lean value does not compute a Hadamard finite part.
- Cite Mathlib's `ContractingWith.apriori_dist_iterate_fixedPoint_le` in §4.5. Applied at
  iteration one to the self-map of the closed ball, it gives exactly the factor `q/(1−q)`.
  Keep the complex displacement and family results. TauCeti's `rouche_symm` and
  `argumentPrinciple_windingNumber` and completed ConformalMapping §§5.4–5.7 supply much of
  Layer 2. Identify the actual implementation of the loop index when porting. I found
  `continuousIndex` in the specification but no declaration under that spelling on main.
- Mathlib [#47841](https://github.com/leanprover-community/mathlib4/pull/47841) proposes
  the argument principle for meromorphic functions on a closed disc and a count for
  `f(z) = w`. A disc version can supply the interior count after a conformal change of
  variable. One still needs control at infinity and a limit to the boundary when the
  function is only continuous there.
- HilbertTransformOnTheLine §§1.1 and 2.1 cover Hölder points and almost-everywhere limits.
  The three copied definitions agree with `Analysis/Fourier/RieszTransform/Hilbert/Pointwise/Basic`.
  Use `hasHilbertTransformAt_of_holderOnWith` for the Hölder specialization.
  Pending [#6096](https://github.com/TauCetiProject/TauCetiRoadmap/pull/6096) §3.2 relates the
  mean of two limits on a cut to the Hilbert transform for half-line data. Preserve the local
  Dini extension, boundary derivatives and decay at infinity here. The polynomial tests in
  [#4688](https://github.com/TauCetiProject/TauCetiRoadmap/pull/4688) and family crossings in
  [#4789](https://github.com/TauCetiProject/TauCetiRoadmap/pull/4789) are adjacent. I found
  no competing general signed count or positive-level criterion for Cauchy derivatives.

## HermiteExpansionsInPolarCoordinates

[Specification](Roadmaps/HermiteExpansionsInPolarCoordinates/README.md)

**Recommend early (math.CA).** The identity `hermiteMap_normSq_pow_mul` is the right centre.
At radial degree one it sends `r²h` to `(r² − 2l − d)h`, agreeing with the proposed Laguerre
normalization. It links a polynomial identity over commutative rational algebras to a normalized
Hilbert basis over real or complex scalars in every positive dimension. Keep the sphere *mean*
in §2.1 and the parity argument in dimension one. Put the masses and temperatures of §4.3
with the consumers. The weighted Gaussian statement and the thirteen-polynomial example stand
on their own.

- Mathlib supplies `Polynomial.hermite`, `stdGaussian` and polar integration. In TauCeti,
  use `MvPolynomial.jetPairing_eq_sum` and `jetPairing_mul_X` to identify the suggested
  `fischer` with the existing pairing on polynomial inputs. The adjoint rule follows twice
  per coordinate. Avoid a second public pairing. The existing
  `Polynomial.exists_hilbertBasis_pi_laguerreMeasure` uses independent orthant variables.
  The new basis uses one radius and angular harmonics. SpecialFunctionsHigherSpheres §4.6
  and SpecialFunctionsMotionGroupsBessel §5.2 give another route to the Fourier calculation.
  TauCeti's `fourier_twoPiHermiteFunction` and proposed
  [#3283](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3283) treat the line.
- Mathlib [#41840](https://github.com/leanprover-community/mathlib4/pull/41840) proposes
  Hermite polynomials over arbitrary commutative rings and
  [#42724](https://github.com/leanprover-community/mathlib4/pull/42724) proposes derivatives,
  recurrence, parity and the exponential generating function. Use the resulting univariate
  interface if merged. The exponential of the multivariate Laplacian still needs the
  factorial denominators in the draft's construction.
- A closer overlap than the linear-model comparison in §4.3 is TauCeti's
  `ProbabilityTheory.HasLaw.indepFun_gaussianResidual` in
  `Probability/Distributions/Gaussian/Conditional/Basic`. Apply it to the joint Gaussian
  `(U, U−V)`. The cross block is `S₁`, the second diagonal block is `S₁+S₂`, and the centred
  residual is exactly the centred barycentre. Treat independence as a corollary. Its
  pseudoinverse formulation also allows singular sums. Keep the explicit covariance and
  converse for scalar weights, including zero variances. Restrict the opening positive
  definiteness assumption on `S₁+S₂` to the inverse-based formula. It excludes the draft's
  own check `v₁ = v₂ = 0`. The Lean scalar theorem correctly allows this case. Its docstring
  should say `a v₁ = b v₂` since inverse variances need not exist.
- In §3.3 require convergence of the inner Bessel series separately from the `HasSum` for
  the outer series. At negative integral parameters the initial reciprocal gamma factors
  vanish. Justify continuation in the parameter by local uniform convergence, or supply a
  coefficient proof. The existing `Polynomial.hasSum_laguerre_generating` varies the parameter
  with the index and does not discharge this target. Prioritize §§2.2 and 3.2 for the
  collision proposal.

## LinearFlowsOnToriAndSmallDivisors

[Specification](Roadmaps/LinearFlowsOnToriAndSmallDivisors/README.md)

**Strong candidate (math.DS).** Lead with smooth solvability, its converse and the family
theorem across resonances (§§4.3, 5.1, 7.1). The latter explains why a smooth solution can
exist even on Liouville fibres. It has a sharp contrast with §7.2, where the Fourier
coefficient grows as `1/x`. The finite index type, separate treatment of flows and translations,
compact Hausdorff minimal systems in §2.1 and Banach-valued periodic criterion are all well
chosen. Keep magnetic terminology in examples. The compact-space theorems deserve names
and modules independent of torus coordinates.

- The continuous necessity assertion in §1.1 is already
  `TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt` in
  `Analysis/Fourier/Torus/Decay`, including the derivative at time zero. Use it as an input.
  Likewise use `TauCeti.linearTorusFlow` for `torusFlow`. TauCeti's
  `Analysis/Fourier/Kronecker` gives nonresonant single-orbit averages. Uniformity in the
  starting point and the projection onto *all* resonant modes distinguish §1.2.
  Pending [#3338](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3338) treats circle
  homeomorphisms and Denjoy–Koksma bounds along denominators. These bounds do not give
  bounded sums for every iterate as required in §2.1.
- In §4.1 explain how `exists_contDiff_isFlowSolution` gives the directional derivative
  even for `k = 0`. Integrate the finite Fourier identities along each orbit and pass to
  uniform limits for both series, then apply the fundamental theorem of calculus.
  Mathlib's `UnitAddTorus.hasSum_sq_mFourierCoeff` provides Parseval for the estimates.
  The Sobolev bound must explicitly select the mean-zero solution. With `g = 0` another
  solution is any nonzero constant and violates the displayed inequality.
- In §3.2 intersect the indicated dense open sets also with the complements of all
  nontrivial resonance hyperplanes. The small nonzero divisors in the proof do not
  themselves exclude a different, exactly zero divisor. In §2.3 the separate resonance
  condition in `exists_memLp_two_solution_iff` correctly handles Lean's division by zero.
  Keep both clauses.

## PeriodAndActionIntegralsOfPotentialWells

[Specification](Roadmaps/PeriodAndActionIntegralsOfPotentialWells/README.md)

**Strong candidate after clarifying singular energies (math.CA).** The measure formulation
with strict sublevels handles atoms, and §2.2 localizes differentiability at the turning
points. The two-sided finite part in §3.2 and reconstruction up to the freedom to shift
both inverse branches in §4.2 justify the project independently of mechanics. Keep the
one-dimensional order structure for wells. Retain the ball formula as a short application
of the general theory.

- The opening claim about oscillations needs the regularity assumptions of §2.4. More
  importantly, `wellPeriod` is a real Bochner integral. For the cubic turning point in the
  draft's own §2.2 check at `E = 1` the integral diverges and Lean returns zero. Keep
  `√(2π) J_(1/2)` in extended nonnegative reals for arbitrary energies and prove its
  conversion to `wellPeriod` at finite values. In §§4.1–4.4 use almost-everywhere finiteness
  for inversion and equality of pushforward measures for pointwise equality. Apply Fatou
  to the extended integral before concluding finiteness in §4.4.
- In §3.3 scaling by `(ε/c)^(1/p)` leaves a moving singularity, so direct dominated
  convergence needs justification. Cut at a small fixed positive point, use the monotone
  coordinate `s = V(y)/ε` near zero and dominate the scaled integrand by a constant times
  `s^(1/p−1)/√(s−1)` on `s > 1`. The tail is integrable precisely for `p > 2`.
- §2.4 has more direct reuse than the supplier paragraph suggests. Translate the turning
  interval into positive radii, take mass one and angular momentum zero, and apply
  `TauCeti.periodic_of_forall_hasDerivAt_effectivePotential` in `CentralForce/Oscillation`.
  Its companion `exists_mem_Ioo_fst_eq_of_forall_hasDerivAt_effectivePotential` gives the
  two strict legs of the oscillation, excluding earlier returns. The new interface is the
  *least* period and its identification with the sublevel integral.
- `FractionalIntegralsAndAbelIntegralEquations` §§1.2, 2.1 and 3.1 already specify the
  function-level composition, injectivity and Abel inversion. Use Mathlib's
  `integral_fun_norm_addHaar` for the radial reduction in §5.1. In §5.2 distinguish
  continuous input from an integrable inverse with a nonzero right limit of the density
  at zero. For the sinusoidal check specify the actual affine density. For example,
  `r(φ) = a + bφ` gives `G(y) = (a + 2by)/(π√(2y))` on the positive interval. This
  immediately gives the sign test and explains the role of the intercept.
  Pending [#3402](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3402)
  shares the near-circular limit for a particular radial weight. Coordinate that
  specialization, keeping the general weighted limit here. In §3.1 make the limit
  `E ↓ U(x₀)` explicitly one-sided. The analytic extension has value `2π/√k` at the
  minimum, whereas the defining strict sublevel integral there is zero.
## QuadraticFunctionalsWithSingularEndpoints

[Specification](Roadmaps/QuadraticFunctionalsWithSingularEndpoints/README.md)

**Strong candidate after clarifying two proof steps (math.CA).** The unifying problem is
nonnegativity on compactly supported tests, its detection by a principal solution and the
effect of joining intervals at a singular point. The simple-pole jump is a useful second
boundary invariant. Keep the scalar real equation in divergence form, arbitrary powers and
one-sided asymptotic bounds. The order and positivity arguments use this generality well.
The names associated with plasma stability belong in the examples. Call the outer solution
a normalized two-sided Dirichlet solution when first introducing it.

- In §2.3 justify dividing by the solution before using the Riccati equation. Under the
  strict subcritical inequality §2.1 gives local nonnegativity and §1.3 a positive solution
  there. The Wronskian then makes the ratio of any independent solution to this one
  strictly monotone. Thus a nonzero solution has at most one zero there. Use
  `log |v|` on the resulting interval. The limiting autonomous equation identifies
  candidate exponents. Supply a trapping or integral-equation argument for existence and
  uniqueness of the branch tending to `Ap₁` under mere convergence of coefficients.
  Keep the power-rate assumption for the stronger normalized asymptotics. The logarithmic
  counterexample in §2.2 explains why the critical regime must be separate.
- In §3.1 include continuity and strict positivity of `f` on `(0,b]` and continuity of
  `g` there as in Lean. The local lower bound for `f` justifies the unweighted smoothing
  step. Consider proving convergence in the weighted norm with squared terms
  `f|(u−φ)'|²` and `x^(α−2)|u−φ|²`. The current `exists_trial_sub_energy_lt` only
  approximates one number. Rescaling any test of the correct sign can match that number
  exactly. Keep the energy conclusion as the corollary needed for positivity.
- In §4.1 distinguish a pointwise solution from a solution of the integral system.
  On compact intervals away from zero the derivative of `y'` is integrable. Apply
  Mathlib's `intervalIntegral.integral_eq_sub_of_hasDerivAt` there before using TauCeti's
  Carathéodory theory for `(y, y' − cy log x)`. This preserves the useful distinction
  between integrable remainder for limits and continuous remainder for classical existence.

**Reuse.** Pending [#3530](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3530)
§§1.3–1.4 treats regular Sturm comparison and Picone identities. Cite its pending status.
The accepted `OperatorTheory/UnboundedOperators` covers operator realizations, extensions
and the inverse-square example. TauCeti's `mul_wronskian_eq_of_sturmLiouville` requires
a differentiable leading coefficient and differentiable first derivatives. The proposed
`exists_wronskian_eq` only differentiates the flux, a genuine improvement. For §2.1 reuse
`hardy_rpow_weight_le` and `hardy_tail_rpow_weight_le` with `p = 2` and `ε = α/2` on the
two sides of `α = 1`. TauCeti's `radialHardy_weighted_remainder` also gives the exact
power case `α = m+2` for natural `m`. The variable-coefficient threshold, separation at an
interior zero and derivative of the jump remain distinct targets.

## TemperedDistributionsHomogeneousAndPrincipalValue

[Specification](Roadmaps/TemperedDistributionsHomogeneousAndPrincipalValue/README.md)

**Recommend as an amendment after corrections (math.CA).** The upstream directory and metadata
already exist. I compared the local files with the [accepted roadmap][tempered].
The new §§2.4–2.8 give the explicit finite part at the critical degree, the delta coefficient
on differentiation and the Fourier symbol for integrable angular data. The general Euclidean
space and vector-valued distributions make the three-dimensional Hessian a useful check.

- Add measurability of `f` to the first two claims in §2.4, as in the Lean
  `AEStronglyMeasurable` hypotheses. With `k = 0`, take `f` to be the indicator of a
  non-Lebesgue-measurable subset of the unit interval and take strictly positive Gaussian
  `K,g`. All three bounds hold, yet measurable sections of the product would imply
  measurability of `f`. The weighted estimate is useful beyond Schwartz data. The last
  Schwartz identity is a corollary of TauCeti's
  `TemperedDistribution.integral_smul_schwartzConvolution`.
- Correct the first-pole limit in §2.6. For the **ordinary integral**, approach `−n` from
  `Re z > −n`, or explicitly use meromorphic continuation on the punctured neighbourhood.
  Take a Gaussian test with value one at zero. From the left the radial integral contains
  `r^(−1−ε)` and diverges. Lean's default zero leaves an uncancelled pole. In §2.8 require
  a proof of weighted integrability of `sphericalSymbol Ω` with exponent `n+1` from
  `Ω ∈ L¹(S)`, since `ofIntegrableWeighted` defaults to zero on failure. By rotation
  invariance the weighted integral in ξ of the absolute logarithm for fixed θ is
  independent of θ. Integrate first in ξ and apply Tonelli.
- Mathlib supplies the tempered Fourier machinery and polar change of variables. TauCeti's
  `hasWeakFDerivOn_norm_rpow_mul_inner` requires `s > −n`, exactly excluding the endpoint
  in §2.7. Its `TemperedDistribution.principalValueInv` covers the one-dimensional odd case.
  RelativisticQuantumFieldTheory §6.7 already asks for the moment obstruction and explicitly
  treats the logarithmic anomaly for `1/|x|`. Specify agreement on compactly supported tests
  with the same subtraction radius, allowing a delta term if the normalization changes.
  The explicit Schwartz action and general angular Fourier formula justify the amendment.

Mathlib [#36595](https://github.com/leanprover-community/mathlib4/pull/36595) proposes
an embedding for locally integrable functions with polynomial growth outside a compact set.
Prove agreement by testing on Schwartz functions. Keep the weighted integral condition for
§2.4 because it also allows arbitrarily high narrow spikes at infinity.

On main, `Analysis/Distribution/TemperedDistribution` includes `Weighted`,
`PrincipalValue/{Basic,Fourier,Log}` and `DiracComb`. In particular
`derivCLM_ofIntegrableWeighted_log_abs`, `fourier_principalValueInv` and `fourier_diracComb`
already implement inherited targets. Pending
[#6098](https://github.com/TauCetiProject/TauCetiRoadmap/pull/6098) concerns the Radon
transform. Its use of distributional Fourier theory does not duplicate the general
angular finite part.

[tempered]: https://github.com/TauCetiProject/TauCetiRoadmap/pull/5880

## TransportTheoremsForMovingDomainsAndLevelSets

[Specification](Roadmaps/TransportTheoremsForMovingDomainsAndLevelSets/README.md)

**Recommend after correcting the corollaries (math.DG).** The central results differentiate
integrals on parametrized cubes, periodic surfaces and regular level sets. Keeping these
models distinct is a strength. A periodic parametrization need not be an embedding. Conversely
a regular level need not have global periodic coordinates. Keep the arbitrary dimension,
compact sets without boundary regularity and the weak derivative argument at regular levels.
Retain Layer 5 as an application of signed Jacobians and periodic cancellation.

- In §5.2 fixing the enclosed quantity does **not** make the relative flux zero in the
  presence of sources. Its outward integral then equals the integrated source. Take a
  stationary unit ball, `ρ = 1`, `Γ(x) = x` and `S = d`. The mass stays fixed and the
  outward flux is `d` times the volume. Require zero integrated source and an actual
  enclosed region with no other boundary flux, or give the full balance. The Lean
  `deriv_add_deriv_eq_of_moving_shell` correctly retains the source. Keep its determinant
  form at singular coordinates. To use `∇r` and normalized averages separately, require
  a local inverse and nonzero normalizing integral.
- In §2.1 volume is constant on **each connected component** of the open time set.
  On disjoint intervals one can choose two different constant dilations with `u = 0`.
  In §5.1 retain `r₀ < r` from `hasDerivAt_volume_shell`. For `r < r₀` the proposed
  `Ioc r₀ r` is empty. A signed volume can instead cover both orders.
- In §3.1 take a complete normed value space `G` for a substantive Bochner theorem.
  The prototype assumes completeness of the ambient `F` alone. Mathlib's
  `integral_of_not_completeSpace` makes every displayed integral zero for incomplete
  `G`, even for zero-forms. An alternative is integration in the completion.
  In §3.2 the boundary line integral is meaningful for velocity along the surface.
  Rewriting it as a curl needs a differentiable ambient extension. Keep the face formula
  for arbitrary motions with self-intersections.

**Reuse.** The notes' early Piola search has been superseded. The README already consumes
`sum_fderiv_adjugate_eq_zero_of_comm`. TauCeti also has the pointwise
`sum_fderiv_fderivCofactorRow_eq_zero`, the weak
`ContDiffOn.isSolenoidalOn_fderivCofactorRow` and the affine
`sum_fderiv_affineFluxPullback`. Keep the nonlinear transform with singular derivative.
Mathlib's `integral_image_eq_integral_abs_det_fderiv_smul` handles change of variables.
TauCeti's `integral_normDet_adjoint_fderiv_smul_eq_integral_setIntegral_fiber` gives coarea.
Continuity of the level integral permits passage from almost every level to the specified
regular one. This is the main addition in §4.1. The accepted `FlowMatching` §1.2,
`IncompressibleFluids` §6.1 and `GeometricMeasureTheory` cover related flow Jacobians,
Euler circulation and geometric integration. I found no pending proposal supplying the
moving-shell theorem with this regularity.
