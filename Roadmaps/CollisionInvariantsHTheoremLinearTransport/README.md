# Roadmap: collision invariants, the H-theorem and linear transport

**Summary.** Let `(v, w) ↦ (v′, w′)` run through the maps of `ℝ^d × ℝ^d` that preserve `mv + m′w`
and `m|v|² + m′|w|²`, for given positive numbers `m` and `m′`. This roadmap determines the
measurable solutions of the functional equation `ψ(v′) + φ(w′) = ψ(v) + φ(w)`, and of the
corresponding system for a family of functions `ψ_i` with numbers `m_i`. In the kinetic theory of
gases such a map is a collision of two particles, the `m_i` are the masses of several species, and
the solutions are the conserved quantities. From the solution the roadmap derives the equality case
of Boltzmann's H-theorem, the kernel and coercivity of the linearized collision operators, and the
structure of their response to linear sources. It treats the Boltzmann operator for general kernels
and the Landau operator for general weights together, in every dimension `d ≥ 2`. Its main theorems
are the following.

- Let `g` be a map of a vector space of dimension at least two into itself such that `g(v) − g(w)`
  is a multiple of `v − w` for all `v` and `w`. Then `g(v) = a + cv`. The same holds almost
  everywhere when the hypothesis holds for almost all pairs and the measure charges no line. It
  holds for a family of maps on `ℝ^d`, for Lebesgue measure, in which only members `g_i(v)` and
  `g_j(w)` of a connected set of pairs are compared, even when no member is compared with itself.
- Let the measurable functions `ψ_i` satisfy `ψ_i(v′) + ψ_j(w′) = ψ_i(v) + ψ_j(w)` for almost all
  collisions, for the pairs `(i, j)` of a set in which every index occurs and which connects all
  indices. Then `ψ_i(v) = α_i + m_i(b·v + c|v|²)` almost everywhere, with `b` and `c` independent of
  `i`.
- Under the same condition on the pairs, and for kernels that are positive on a set of angles of
  positive measure (Boltzmann) or at almost every distance (Landau), integrable densities `f_i ≥ 0`,
  none of them zero, have vanishing entropy production exactly when they are Maxwellians, which are
  multiples of the Gaussian densities with covariance `(m_iβ)⁻¹I`, with one `β` and one mean. For
  the Boltzmann operator this needs no regularity, moments or positivity of the densities; for the
  Landau operator the densities have locally integrable weak gradients.
- For kernels `b(cos θ)` that depend on the angle only, called Maxwell molecules, the linearized
  Boltzmann operator has the spectral gap `½ ∫ (1 − cos²θ) b(cos θ) dσ`, and the linearized Landau
  operator with weight one has the gap `4(d − 1)`; both constants are attained. Hard potentials have
  a spectral gap as well.
- Let `A` be a symmetric coercive form and `M` a skew form on a Hilbert space. The response
  operators of `A + M` and `A − M` are adjoint, which is the Onsager–Casimir reciprocity of
  transport coefficients, and the skew part does not raise any diagonal coefficient.
- In `ℝ³` the linear maps of symmetric trace-free matrices that commute with the rotations about an
  axis form a space of dimension five. The space for vectors has dimension three. So the response of
  the linearized operators with a rotation term has eight coefficients, which for Maxwell molecules
  are computed in closed form; they are the viscosities and heat conductivities of a gas in a
  magnetic field.

The roadmap builds on four others. FluidMechanicsAndKineticTheoryDictionary defines the Boltzmann
and Landau operators for one species, with their kernels, and states no theorem about entropy.
HardSphereDynamicsAndKineticLimits supplies Maxwellians and the elastic collision map, proves that
the span of `1`, `v_1`, …, `v_d` and `|v|²` is conserved, and leaves the converse to a roadmap on
the Boltzmann equation. SpecialFunctionsHigherSpheres supplies the Funk–Hecke formula, with which
the operators for Maxwell molecules are diagonalized, and HermiteExpansionsInPolarCoordinates the
basis of the Gaussian `L²` in which they are diagonal. KineticHypocoercivity, which proves
relaxation of spatially inhomogeneous linear equations from a microscopic spectral gap, is a natural
consumer of the gaps proved here.

Layer 1 treats maps with parallel increments. Layer 2 determines the collision invariants and the
densities whose products are invariant. Layer 3 proves the H-theorem with its equality case. Layer 4
treats the linearized operators. Layer 5 treats coercive forms with a skew part on a Hilbert space,
and Layer 6 the maps that commute with rotations, ending with the response coefficients of the
linearized operators with a rotation term. Layers 1, 5 and the first half of Layer 6 are independent
of kinetic theory.

## Conventions

- **Space and measure.** `E = ℝ^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure, `d ≥ 2`
  unless stated otherwise. `dσ` is the sphere measure of Lebesgue measure,
  `MeasureTheory.Measure.toSphere`, of total mass `|S^(d−1)|`.
- **Species.** `ι` is an index type, finite wherever a sum over it occurs, with numbers `m_i > 0`,
  called masses. Its elements are called species, as they are species of particles in applications.
  A relation `r` on `ι` says which species are compared; it may relate a species to itself. The
  *connection hypothesis* on `r` is: every species is related, in one order or the other, to some
  species, and `r` generates a single equivalence class (Mathlib `Relation.EqvGen`). The first part
  follows from the second if there are at least two species; for one species it says that the
  species is related to itself. Witness: if `r` relates only `1` to `2`, the hypothesis holds for
  `ι = {1, 2}`.
- **Collisions.** `z = v − w` is the relative velocity, and `σ ∈ S^(d−1)` is its direction after the
  collision. With `c = (m_i v + m_j w)/(m_i + m_j)`, `v′ = c + (m_j/(m_i + m_j))|z|σ` and
  `w′ = c − (m_i/(m_i + m_j))|z|σ`. For equal masses this is the σ-representation of
  FluidMechanicsAndKineticTheoryDictionary. The deflection angle is given by `cos θ = ⟨z/|z|, σ⟩`.
  Witness: masses `1` and `3`, `v = (1, 0)`, `w = 0`, `σ = (0, 1)` give `v′ = (1/4, 3/4)`,
  `w′ = (1/4, −1/4)`.
- **Maxwellians.** The Maxwellian of particle mass `m`, number density `ρ`, inverse temperature `β`
  and mean velocity `u` is `ρ(mβ/2π)^(d/2) e^(−mβ|v − u|²/2)`. For `m = 1` it is the Maxwellian of
  mass `ρ` of HardSphereDynamicsAndKineticLimits §9.7. Densities `f_i` are *common Maxwellians*
  (`IsCommonMaxwellian`) if `f_i` is almost everywhere such a Maxwellian of mass `m_i` and some
  density `ρ_i > 0`, with `β` and `u` independent of `i`.
- **Kernels.** The Boltzmann kernels are measurable functions `B_ij(r, cos θ) ∈ [0, ∞]`. The Landau
  kernels are `a_ij(z) = α_ij(|z|)(|z|²I − z ⊗ z)` with measurable weights `α_ij ≥ 0`, as in
  FluidMechanicsAndKineticTheoryDictionary §6.4. Coupling constants are part of `B_ij` and `α_ij`.
  In integrands `0 · ∞ = 0`. Sums over pairs run over ordered pairs `(i, j)`, and `B_ij = B_ji`,
  `α_ij = α_ji` where a conservation law or an entropy identity is stated. In `d = 3` the Coulomb
  interaction is `α(r) = r^(−3)`.
- **Signs.** Entropy productions and the quadratic forms of the linearized operators are
  nonnegative, with values in `[0, ∞]`. The linearized operator itself is nonpositive.
  `H(f) = ∫ f log f`, so `H` decreases.
- **Parallel.** `x ∥ z` means `x = kz` for a real `k`; so `0 ∥ z`, and `x ∥ 0` only for `x = 0`.

## Layer 1: maps with parallel increments

### 1.1 All pairs

- **The characterization** (`parallel_increments_iff`). Let `V` be a vector space of dimension at
  least two over a division ring `K`, and `g : V → V`. Then `g(v) − g(w) ∈ K(v − w)` for all `v, w`
  if and only if there are `a ∈ V` and `c ∈ K` with `g(v) = a + cv` for all `v`. Route: subtract
  `g(0)`, so that `g(v) = c(v)v`; for linearly independent `v, w` compare the coefficients of `v`
  and `w` in `c(v)v − c(w)w = k(v − w)` to get `c(v) = c(w)`; for dependent nonzero `v, w` pass
  through a third vector that is independent of both.
- For a linear map `g` this is the statement that a linear map which maps every vector to a multiple
  of itself is a homothety, with `c` in the centre of `K`; it is Mathlib's
  `LinearMap.exists_mem_center_apply_eq_smul_of_forall_notLinearIndependent`.

**Checks.**

- In dimension one every map has parallel increments, for instance `g(x) = x²` on `ℝ`.
- Over `𝔽₂` in dimension two the statement holds: there are `4 · 2 = 8` maps `a + cv`, and these are
  all the maps with parallel increments.
- The quarter turn `J` of `ℝ²` is linear and `Jv − Jw` is orthogonal to `v − w`; it is excluded.

*Needs:* Mathlib `LinearMap.exists_mem_center_apply_eq_smul_of_forall_notLinearIndependent`,
`Module.rank`.

### 1.2 Almost all pairs

- **The almost everywhere form** (`ae_eq_add_smul_of_ae_parallel`). Let `V` be a real vector space
  with a σ-algebra, and `μ` an s-finite measure on `V` with `μ(ℓ) = 0` for every affine line `ℓ`,
  points included. If `g(v) − g(w) ∥ v − w` for `μ ⊗ μ`-almost every `(v, w)`, then there are `a`
  and `c` with `g(v) = a + cv` for `μ`-almost every `v`. Neither measurability of `g` nor a topology
  on `V` is assumed. Route: by Fubini's theorem for null sets choose `w₀ ≠ w₁` such that the pair
  `(w₀, w₁)` and, for almost every `v`, the pairs `(v, w₀)` and `(v, w₁)` satisfy the hypothesis.
  For `v` outside the line through `w₀` and `w₁` the three points are affinely independent, so the
  three coefficients agree by §1.1's comparison, and `g(v) = g(w₀) + k(v − w₀)` with `k` the
  coefficient of `(w₀, w₁)`.
- Lebesgue measure satisfies the hypothesis for `d ≥ 2`, and so does every measure that is
  absolutely continuous with respect to it.

**Checks.**

- The hypothesis on lines is needed: for point masses at the three points `0, e, 2e` of a line, the
  map with the values `0, e, 0` satisfies the hypothesis on pairs and is not `a + cv` at the three
  points.
- The arc-length measure of a circle in `ℝ²` charges no line, so the theorem holds for it, although
  it is singular with respect to Lebesgue measure.
- The conclusion cannot hold everywhere: changing `g` on a null set preserves the hypothesis.

*Needs:* §1.1; Mathlib `MeasureTheory.Measure.ae_ae_of_ae_prod`,
`MeasureTheory.Measure.addHaar_affineSubspace`.

### 1.3 Families

- **The theorem for families** (`ae_eq_add_smul_of_ae_parallel_family`). Let `V` be a real normed
  space of finite dimension at least two with a Haar measure `μ`, `g_i : V → V` for `i ∈ ι`, and `r`
  a relation with the connection hypothesis. If `g_i(v) − g_j(w) ∥ v − w` for almost every `(v, w)`
  whenever `r i j`, then there are `a` and `c`, independent of `i`, with `g_i(v) = a + cv` for
  almost every `v` and every `i`.
- **Two maps** (the step that contains the difficulty). Let `g(v) − h(w) ∥ v − w` for almost every
  `(v, w)`. Then `g = h = a + cv` almost everywhere. Route, dimension at least three: for generic
  `w₀, w₁` and `v`, the vector `h(w₁) − h(w₀)` lies in the span of `v − w₀` and `v − w₁`; two
  generic choices of `v` give planes that meet in the line `ℝ(w₁ − w₀)`, so `h` has parallel
  increments and §1.2 applies to `h`, and likewise to `g`. Route, dimension two, with an area form
  `[·,·]`: for generic `w₀, w₁, w₂` the equations `[g(v) − h(w_k), v − w_k] = 0`, `k = 0, 1, 2`,
  have differences that are linear in `g(v)` with the independent coefficient vectors `w₁ − w₀` and
  `w₂ − w₀`, and affine in `v`; so `g` is affine almost everywhere, and likewise `h`. For affine
  `g(v) = Lv + a` and `h(w) = L′w + a′` the relation holds for all pairs by continuity; writing
  `v = w + su` and taking the terms of first and second order in `s` gives `L = L′`, `a = a′`, and
  `Lu ∥ u` for every `u`, and §1.1 applies.
- **All pairs.** If the hypothesis holds for all pairs `v ≠ w`, the conclusion holds for every `v`:
  for fixed `v` the vector `g_i(v) − a − cv` is parallel to `v − w` for almost every `w`, hence
  zero.

**Checks.**

- *Lebesgue measure cannot be replaced by a measure that charges no line.* Let `μ` be arc length on
  the unit circle of `ℝ²`, `g(v) = Jv` and `h(w) = −Jw`. For `|v| = |w|` the vector `v + w` is
  orthogonal to `v − w`, so `g(v) − h(w) = J(v + w) ∥ v − w`, but `g ≠ h`. This is the flexibility
  of a bipartite framework whose joints lie on a conic.
- *Finitely many pairs do not suffice in the plane.* For two generic points `v` and two generic
  points `w` in `ℝ²` the space of solutions `(g, h)` has dimension `4`, one more than the dimension
  `3` of the maps `a + cv`; for three and three generic points it has dimension `3`.
- For one species related to itself the theorem is §1.2 for Haar measure.
- The first part of the connection hypothesis is needed: a single species not related to itself is a
  connected family, and its map is arbitrary.

*Needs:* §§1.1 and 1.2; Mathlib `Relation.EqvGen`, `MeasureTheory.Measure.IsAddHaarMeasure`.

## Layer 2: collision invariants

### 2.1 Elastic collisions of unequal masses

Define `postCollision m m′ σ v w = (v′, w′)` by the formulas of the Conventions, and the
ω-representation `S_ω(v, w) = (v − (2m′/(m + m′))⟨v − w, ω⟩ω, w + (2m/(m + m′))⟨v − w, ω⟩ω)` for a
unit vector `ω`.

- **Conservation.** Both preserve `mv + m′w`, `m|v|² + m′|w|²` and `|v − w|`. Conversely, every pair
  `(v′, w′)` with the momentum and energy of `(v, w)` is `postCollision m m′ σ v w` for some `σ`,
  unique if `v ≠ w`.
- **The linear map.** `S_ω` is linear and an involution of determinant `−1`; it is the reflection of
  `E × E`, with the inner product `m⟨v, v₁⟩ + m′⟨w, w₁⟩`, in the hyperplane orthogonal to
  `(ω/m, −ω/m′)`. So it preserves Lebesgue measure. It commutes with `(v, w) ↦ (v + u, w + u)` and
  with `(v, w) ↦ (Rv, Rw)` for `R ∈ O(d)`. For `m = m′` it is the map of
  HardSphereDynamicsAndKineticLimits §2.1.
- **Comparison of the representations.** `S_ω(v, w)` is `postCollision m m′ σ v w` for
  `σ = k − 2⟨k, ω⟩ω`, `k = z/|z|`, and a relation between `(v, w)` and its post-collisional pair
  holds for almost every `(v, w, σ)` if and only if it holds for almost every `(v, w, ω)`. Route:
  for fixed `k`, `ω ↦ σ` is two-to-one off `⟨k, ω⟩ = 0`, and a local diffeomorphism off that null
  set, so images and preimages of null sets are null.
- **The change of variables.** `(v, w, σ) ↦ (v′, w′, k)` is a measure-preserving involution of
  `{v ≠ w} × S^(d−1)` that preserves `|z|` and `cos θ`. Route: in the variables `(c, z)`, of
  constant Jacobian, it is `(c, |z|k, σ) ↦ (c, |z|σ, k)`, which preserves `r^(d−1) dr dk dσ`.
- **The grazing direction.** For `v ≠ w` and a unit vector `ω₀ ⊥ z`, let `ω(s)` be the normalization
  of `ω₀ + sz`. With `μ = mm′/(m + m′)`, the derivative of `S_{ω(s)}(v, w)` at `s = 0` is
  `(−(2μ/m)|z|²ω₀, (2μ/m′)|z|²ω₀)`.

**Checks.**

- Masses `1` and `3`, `v = (1, 0)`, `w = 0`, `ω = (1, 1)/√2`:
  `S_ω(v, w) = ((1/4, −3/4), (1/4, 1/4))`; the momentum is `(1, 0)` and `m|v|² + m′|w|²` is
  `10/16 + 6/16 = 1`.
- As `m′ → ∞` with `w = 0` the map tends to the specular reflection `v ↦ v − 2⟨v, ω⟩ω`.
- In dimension one `S_ω` for `m = m′` exchanges `v` and `w`; for `m ≠ m′` it does not, and for
  `v ≠ w` exactly one other pair has the momentum and energy of `(v, w)`.

*Needs:* HardSphereDynamicsAndKineticLimits §§2.1 and 2.2; FluidMechanicsAndKineticTheoryDictionary
§6.1; Mathlib `MeasureTheory.Measure.toSphere`, `Submodule.reflection`.

### 2.2 The space of collision invariants

Define the linear map `collisionInvariant m` that takes `(α, b, c)`, with `α ∈ ℝ^ι`, `b ∈ E` and
`c ∈ ℝ`, to the family `ψ_i(v) = α_i + m_i(⟨b, v⟩ + c|v|²)`.

- Every such family satisfies `ψ_i(v′) + ψ_j(w′) = ψ_i(v) + ψ_j(w)` for all collisions of all pairs,
  and `∇ψ_i(v)/m_i = b + 2cv`.
- **Dimension** (`finrank_range_collisionInvariant`). For `ι` finite and nonempty and `d ≥ 1` the
  map is injective and its range has dimension `|ι| + d + 1`.
- The range is invariant under translations of the velocity, applied to all species, and under
  `O(d)`.
- A sequence in the range, for `ι` finite, that converges almost everywhere, or in `L¹_loc`, for
  every species converges to an element of the range almost everywhere. Route: the range is
  finite-dimensional, and its elements are determined by their values at finitely many points,
  chosen off a null set.

**Checks.**

- One species, `d = 3`: dimension `5`. Two species, `d = 3`: dimension `6`.
- For different masses `ψ_i(v) = |v|²` without the factor `m_i` is not invariant: masses `1` and
  `3`, `v = (1, 0)`, `w = 0` and the collision of §2.1's first Check give
  `|v′|² + |w′|² = 10/16 + 2/16 = 3/4 ≠ 1`.
- For `ι` empty the range is `0`, which is why `ι` is nonempty.

*Needs:* §2.1; Mathlib `Module.finrank`, `gradient`.

### 2.3 Gradients with parallel differences

- **The theorem** (`ae_eq_collisionInvariant_of_parallel`). Let `ψ_i` have the locally integrable
  weak gradient `G_i` on `E`, and let `r` satisfy the connection hypothesis. If
  `G_i(v)/m_i − G_j(w)/m_j ∥ v − w` for almost every `(v, w)` whenever `r i j`, then `(ψ_i)` is
  almost everywhere a collision invariant of §2.2. Route: §1.3 gives `G_i(v) = m_i(a + cv)`, which
  is the gradient of `m_i(⟨a, v⟩ + c|v|²/2)`, and a function with zero weak gradient on `E` is
  almost everywhere constant (Tau Ceti `TauCeti.HasWeakFDerivOn.exists_ae_eq_const`).
- **Smooth collision invariants.** If the `ψ_i` are continuously differentiable and
  `ψ_i(v′) + ψ_j(w′) = ψ_i(v) + ψ_j(w)` for all collisions whenever `r i j`, then `(ψ_i)` is a
  collision invariant of §2.2. Route: differentiate along the grazing direction of §2.1 to get
  `⟨∇ψ_i(v)/m_i − ∇ψ_j(w)/m_j, ω₀⟩ = 0` for all `ω₀ ⊥ v − w`, which is the hypothesis of the
  theorem.

**Checks.**

- For one species of unit mass, `ψ(v) = v₁²` has `∇ψ(v) − ∇ψ(w) = 2(v₁ − w₁)e₁`, which is not
  parallel to `v − w` in general.
- In dimension one the hypothesis is empty and every `ψ` satisfies it.
- For two species with `r` relating only `1` to `2`, the theorem gives the common `b` and `c`
  without a comparison of `G₁` with itself.

*Needs:* §§1.3, 2.1 and 2.2; Tau Ceti `TauCeti.HasWeakFDerivOn`,
`TauCeti.HasWeakFDerivOn.exists_ae_eq_const`.

### 2.4 Measurable collision invariants

- **The theorem** (`ae_eq_collisionInvariant_of_postCollision`). Let `d ≥ 2`, let `r` satisfy the
  connection hypothesis, and let `ψ_i : E → ℝ` be measurable with
  `ψ_i(v′) + ψ_j(w′) = ψ_i(v) + ψ_j(w)` for almost every `(v, w, σ)` whenever `r i j`. Then `(ψ_i)`
  is almost everywhere a collision invariant of §2.2. Chapman–Cowling §3.2, p. 50, argue for one
  species in three dimensions by counting the conserved scalars of an encounter; the statement and
  the proof here are for measurable functions.
- **Sets of angles** (`ae_eq_const_of_ae_inner_mem`). Let `A ⊆ ℝ` be measurable such that
  `{σ : ⟨e, σ⟩ ∈ A}` has positive measure in `S^(d−1)`, `d ≥ 2`, for a unit vector `e`. If a
  measurable `g` on the sphere satisfies `g(k) = g(σ)` for almost every pair with `⟨k, σ⟩ ∈ A`, then
  `g` is almost everywhere constant. So the hypothesis of the theorem for almost every `(v, w, σ)`
  follows from the same relation for almost every `(v, w, σ)` in a set that contains, for almost
  every `(v, w)`, a set of `σ` of positive measure that depends on `|v − w|` and `cos θ` only.

*Route for sets of angles.* Replace `g` by the bounded function `h = arctan ∘ g`. By the Funk–Hecke
formula the operator with the kernel `1_A(⟨k, σ⟩)` has on harmonics of degree `l` the eigenvalue
`λ_l = ∫ 1_A(⟨e, σ⟩)P_l(⟨e, σ⟩) dσ`, with `P_l` as in §4.3, and `λ_l < λ_0` for `l ≥ 1`, since
`|P_l| < 1` almost everywhere. As `∫∫ 1_A (h(k) − h(σ))² = 0`, only the component of degree `0` of
`h` is not zero. For the consequence note that for fixed `|v − w|` and centre of mass both sides of
the relation are values of one function, at `σ` and at `k = z/|z|`.

*Route for the theorem.* The case of locally integrable invariants has a short proof, given first;
the general proof does not use it.

- **Locally integrable invariants.** If the `ψ_i` are locally integrable, convolve them all with one
  smooth compactly supported `φ`. The convolutions satisfy the relation, because `S_ω` commutes with
  common translations; by continuity they satisfy it for all collisions, so §2.3 applies. Let `φ`
  run through an approximate identity and use the closedness in §2.2, on finite sets of species.
- **Measurable invariants.** For `t ∈ ℝ` put `f_i = e^{itψ_i} e^{−m_i|v|²/2}`, an integrable complex
  function with `f_i(v′)f_j(w′) = f_i(v)f_j(w)`. Convolve `f_i` with the Gaussian proportional to
  `e^{−m_i|v|²/(2ε)}`. The product of the Gaussians of `i` and `j` is invariant under the
  measure-preserving linear map `S_ω`, so the convolutions `F_i` satisfy the same relation, for all
  collisions; they are real analytic and not identically zero.
  - *No `F_i` has a zero.* Let `F_i(v₀) = 0` and `r i j` (or `r j i`). For every `w` the product
    `F_i(v′)F_j(w′)` vanishes for all `σ`, and by analyticity on the connected sphere `S^(d−1)` one
    factor vanishes for all `σ`. The two closed sets of `w` so defined cover `E`, so one of them has
    interior. If it is that of `F_i`, the choice `σ = −z/|z|`, for which `v′` is a nonconstant
    affine function of `w`, shows that `F_i` vanishes on an open set; if it is that of `F_j`, the
    choice `σ = z/|z|`, for which `w′ = w`, shows the same for `F_j`. Both contradict analyticity.
  - *Logarithms.* So `F_i = e^{θ_i}` with `θ_i` smooth on the simply connected `E`. The function
    `θ_i(v′) + θ_j(w′) − θ_i(v) − θ_j(w)` is continuous on a connected set, has values in `2πiℤ` and
    vanishes for `σ = z/|z|`. So it is zero, and §2.3, applied to the real and imaginary parts,
    gives `θ_i = α_i + m_i(⟨b, v⟩ + c|v|²)` with complex `α_i`, `b`, `c`.
  - *Removing the convolution.* The Fourier transform of `f_i` is the quotient of two Gaussian
    exponentials, hence the exponential of a quadratic polynomial, and since `f_i` is square
    integrable, `f_i` itself is the exponential of a quadratic polynomial, again with quadratic and
    linear parts `m_i` times common ones. As `|f_i| = e^{−m_i|v|²/2}`, there are real numbers with
    `e^{itψ_i(v)} = e^{i(α_i(t) + m_i(⟨b(t), v⟩ + c(t)|v|²))}` for almost every `v`.
  - *Dependence on `t`.* The functions `v ↦ e^{i(α + ⟨b, v⟩ + c|v|²)}` form, with multiplication and
    convergence in measure on bounded sets, a topological group isomorphic to `S¹ × ℝ^d × ℝ`: if
    such functions converge to `1` in measure on a ball, their translates by small vectors do, and
    the quotients show that `b` and `c` tend to zero. The map `t ↦ e^{itψ_i}` is a continuous
    homomorphism of `ℝ` into this group. So `b(t) = tb`, `c(t) = tc`, and `e^{iα_i(t)} = e^{itα_i}`.
    Then `e^{it(ψ_i − q_i)} = 1` almost everywhere for all rational `t`, with `q_i` the invariant
    given by `(α_i, b, c)`, and `ψ_i = q_i` almost everywhere.

**Checks.**

- Measurability is needed: for an additive non-measurable `A : ℝ → ℝ`, `ψ(v) = A(|v|²)` satisfies
  the relation for one species, for all collisions.
- `d ≥ 2` is needed: in dimension one, for equal masses, `{v′, w′} = {v, w}` and every `ψ` is
  invariant.
- The relation for a single `cos θ` is not the hypothesis: a set of angles of positive measure is
  needed. For `d = 2` the function `g(φ) = cos 3φ` on the circle has equal values at any two points
  at the angle `2π/3`.
- For one species, `d = 2` and `ψ = v₁²`, the collision `v = (1, 0)`, `w = 0`, `σ = (0, 1)` has
  `v′ = (1/2, 1/2)`, `w′ = (1/2, −1/2)` and changes `1` into `1/2`.

*Needs:* §§2.1, 2.2 and 2.3; SpecialFunctionsHigherSpheres §§2.2, 3.1, 4.1 and 4.3; Mathlib
`MeasureTheory.convolution`, `fourierIntegral_gaussian`, `AnalyticOnNhd`,
`MeasureTheory.TendstoInMeasure`, `MeasureTheory.Measure.toSphere`.

### 2.5 Densities with invariant products

- **The theorem** (`isCommonMaxwellian_of_mul_postCollision`). Let `d ≥ 2`, let `r` satisfy the
  connection hypothesis, and let `f_i ≥ 0` be integrable, none of them zero almost everywhere. If
  `f_i(v′)f_j(w′) = f_i(v)f_j(w)` for almost every `(v, w, σ)` whenever `r i j`, then the `f_i` are
  common Maxwellians. Route: the convolutions `F_i` of §2.4 are positive and smooth and satisfy the
  relation for all collisions, so §2.3 applies to `log F_i` directly. Integrability makes `F_i` a
  Maxwellian of inverse temperature `β_ε` and mean velocity `u`, common to all species. The Fourier
  transform of `f_i` is then the Gaussian exponential of variance `(1/β_ε − ε)/m_i`, a number that
  does not depend on `ε`. It is not negative, because the transform is bounded, and not zero,
  because the transform tends to zero at infinity. So `1/β = 1/β_ε − ε > 0`.
- **Converse.** Common Maxwellians satisfy the relation for every pair of species, by the
  conservation laws of §2.1.

**Checks.**

- Different temperatures: for equal masses, `d = 2`, `f = M` of `ρ = 1, β = 1, u = 0` and `g` the
  same with `β = 2`, at `v = (1, 0)`, `w = 0`, `σ = (0, 1)`: `f(v)g(w) ≈ 0.030727` and
  `f(v′)g(w′) ≈ 0.023930`.
- Integrability is needed: `f = 1` and `f(v) = e^{⟨b, v⟩ + |v|²}` satisfy the relation.
- `f_i = 0` for all `i` satisfies the relation, so the densities are assumed nonzero. If one `f_i`
  is zero and `r` relates `i` to every other species and no others to each other, the others are
  arbitrary.

*Needs:* §§2.1, 2.3 and 2.4; HardSphereDynamicsAndKineticLimits §9.7; Mathlib
`MeasureTheory.convolution`, `fourierIntegral_gaussian`.

### 2.6 Densities with parallel Landau drift

For densities `f_i` with weak gradients `G_i`, the *Landau drift* of the pair `(i, j)` is
`D_ij(v, w) = (f_j(w)/m_i)G_i(v) − (f_i(v)/m_j)G_j(w)` (`landauDrift`).

- **The theorem** (`isCommonMaxwellian_of_landauDrift`). Let `d ≥ 2`, let `r` satisfy the connection
  hypothesis, and let `f_i ≥ 0` be integrable, none of them zero almost everywhere, with locally
  integrable weak gradients `G_i`. If `D_ij(v, w) ∥ v − w` for almost every `(v, w)` whenever
  `r i j`, then the `f_i` are common Maxwellians. No density is assumed positive. Route: the product
  `F(v, w) = f_i(v)f_j(w)` has the weak gradient `(f_j G_i, f_i G_j)`, so the hypothesis says that
  `F` is annihilated, weakly, by the vector fields `z_a D_b − z_b D_a` with `D = ∇_v/m_i − ∇_w/m_j`.
  These have zero divergence and generate the rotations of `z` at fixed centre of mass `c`. So `F`
  is almost everywhere invariant under these rotations, hence a function of `c` and `|z|`, which is
  the hypothesis of §2.5.

**Checks.**

- For common Maxwellians `D_ij(v, w) = −β f_i(v)f_j(w)(v − w)`.
- For positive `f_i` with weakly differentiable logarithms the hypothesis is that of §2.3 for
  `ψ_i = log f_i`.
- The function `f = 1_{|v| ≤ 1}` satisfies the hypothesis where it is locally constant, but it has
  no locally integrable weak gradient; and `f(v)f(w)` is not invariant under collisions.

*Needs:* §§2.1 and 2.5; Tau Ceti `TauCeti.HasWeakFDerivOn`.

## Layer 3: the H-theorem

### 3.1 The Landau operators of several species

For smooth densities the Landau operator of species `i` in the field of species `j` is
`Q_ij(v) = (1/m_i) ∇_v · ∫ a_ij(v − w) D_ij(v, w) dw`, with `D_ij` the drift of §2.6. For one
species with `m = 1` it is the operator `Q_L(f, f)` of FluidMechanicsAndKineticTheoryDictionary
§6.8. The class of *admissible densities* used below consists of the positive `C¹` functions `f`
such that `(1 + |v|)^k f` is bounded for every `k` and `∇ log f` has at most polynomial growth. Let
the weights satisfy `α_ij(r) ≤ C(r^(−a) + r^k)` for some `C`, some `k` and some `a < d + 2`, which
includes Coulomb interactions in `d = 3`.

- **Weak form.** Define `R_ij(φ) = −∫∫ ⟨∇φ(v)/m_i, a_ij(v − w)D_ij(v, w)⟩ dv dw`, which for
  admissible densities converges absolutely for `φ ∈ C¹` with `∇φ` of polynomial growth, and equals
  `∫ Q_ij φ` where `Q_ij` is classical. If `α_ij = α_ji`,
  `R_ij(φ_i) + R_ji(φ_j) = −∫∫ ⟨∇φ_i(v)/m_i − ∇φ_j(w)/m_j, a_ij(v − w)D_ij(v, w)⟩ dv dw`.
- **Conservation laws.** `R_ij(1) = 0`, and `Σ_ij R_ij(φ_i) = 0` for every collision invariant
  `(φ_i)` of §2.2.
- **Entropy production** (`landauEntropyProduction`). For weakly differentiable densities it is
  `½ Σ_ij ∫∫ ⟨D_ij, a_ij(v − w)D_ij⟩/(f_i(v)f_j(w)) dv dw ∈ [0, ∞]`, the integrand being `0` where
  `f_i(v)f_j(w) = 0`. For admissible densities it equals
  `½ Σ_ij ∫∫ f_i(v)f_j(w)⟨ξ_ij, a_ij(v − w)ξ_ij⟩ dv dw`, `ξ_ij = ∇log f_i(v)/m_i − ∇log f_j(w)/m_j`,
  and is finite.
- **The entropy identity.** For admissible densities and `α_ij = α_ji`, `Σ_ij R_ij(1 + log f_i)` is
  minus the entropy production. Route: `D_ij = f_i f_j ξ_ij`, and the weak form symmetrized.

**Checks.**

- Maxwellians are admissible, with `∇log f(v) = −mβ(v − u)`.
- The factor `½` belongs to ordered pairs: for one species the sum has one term, and
  `−∫ Q_L(f, f) log f = ½ ∫∫ f f_*⟨ξ, aξ⟩`.
- The constraint on `a` is where the integral `∫_{|z| ≤ 1} |z|² α(|z|) dz` converges: with
  `α = r^(−a)` it is `∫₀¹ r^(d + 1 − a) dr`, finite exactly for `a < d + 2`. Coulomb in `d = 3` has
  `a = 3 < 5`.
- If the masses are omitted from `ξ_ij`, Maxwellians of different masses at one temperature have
  positive entropy production.

*Needs:* §§2.1, 2.2 and 2.6; FluidMechanicsAndKineticTheoryDictionary §§6.4 and 6.8; Tau Ceti
`TauCeti.HasWeakFDerivOn`.

### 3.2 The Boltzmann operators of several species

For kernels `B_ij` with Grad's cutoff the operator of species `i` in the field of species `j` is
`Q_ij(v) = ∫∫ B_ij(|v − w|, cos θ)(f_i(v′)f_j(w′) − f_i(v)f_j(w)) dσ dw`, defined for almost every
`v` when `∫∫∫ B_ij f_i(v)f_j(w) dσ dw dv < ∞`. For one species it is the operator of
FluidMechanicsAndKineticTheoryDictionary §6.1.

- **Weak form.** If `B_ij = B_ji` and `∫∫∫ B_ij f_i(v)f_j(w)(|φ_i| + |φ_i′| + |φ_j| + |φ_j′|) < ∞`,
  where `φ_i = φ_i(v)`, `φ_j = φ_j(w)` and a prime denotes the value after the collision, then
  `∫ Q_ij φ_i + ∫ Q_ji φ_j = −½ ∫∫∫ B_ij(f_i′f_j′ − f_i f_j)(φ_i′ + φ_j′ − φ_i − φ_j)`. Collision
  invariants of §2.2 therefore satisfy `Σ_ij ∫ Q_ij φ_i = 0`, when the integrals converge.
- **Entropy production** (`boltzmannEntropyProduction`). For measurable densities `f_i ≥ 0` and
  arbitrary measurable kernels it is `¼ Σ_ij ∫∫∫ B_ij Λ(f_i′f_j′, f_i f_j) ∈ [0, ∞]`, where
  `Λ(x, y) = (x − y)(log x − log y)` for `x, y > 0`, `Λ(x, x) = 0`, and `Λ(x, y) = ∞` when exactly
  one of `x, y` is zero (`entropyIntegrand`).
- **The entropy identity.** If `f_i > 0`, `B_ij = B_ji` and the weak form applies to
  `φ_i = log f_i`, then `Σ_ij ∫ Q_ij log f_i` is minus the entropy production. For one species this
  is Chapman–Cowling §4.1, pp. 67–68, Lifshitz–Pitaevskii §4, pp. 11–13, and Villani (2025), p. 18.

**Checks.**

- `Λ(2, 1) = log 2`, `Λ(1, 2) = log 2`, `Λ(1, 1) = 0`, `Λ(1, 0) = ∞`, `Λ(0, 0) = 0`.
- With Lean's `log 0 = 0` the formula `(x − y)(log x − log y)` gives `0` for `(x, y) = (1, 0)`, and
  the theorem of §3.3 would fail for `f = 1_{|v| ≤ 1}`; this is why `Λ` is defined by cases.
- For one species the sum has one term, and the constant `¼` is that of Chapman–Cowling, (4.1, 4),
  and Villani, (2.4). Lifshitz–Pitaevskii, (4.6), p. 13, have the constant `½` with the integrand
  `f_i f_j(x log x − x + 1)`, `x = f_i′f_j′/(f_i f_j)`.

*Needs:* §§2.1 and 2.2; FluidMechanicsAndKineticTheoryDictionary §6.1; Mathlib `Real.log`,
`MeasureTheory.lintegral`.

### 3.3 The equality case

Let `d ≥ 2`, and let the `f_i ≥ 0` be integrable, none of them zero almost everywhere.

- **Boltzmann** (`boltzmannEntropyProduction_eq_zero_iff`). Let `r` satisfy the connection
  hypothesis. Whenever `r i j`, let the set of `σ` with `B_ij(|v − w|, cos θ) ≠ 0` have positive
  measure for almost every `(v, w)`. Then the entropy production is zero if and only if the `f_i`
  are common Maxwellians. Route: `Λ(x, y) = 0` exactly for `x = y`; the statement on sets of angles
  in §2.4; §2.5.
- **Landau** (`landauEntropyProduction_eq_zero_iff`). Let `r` satisfy the connection hypothesis, let
  `α_ij(s) > 0` for almost every `s > 0` whenever `r i j`, and let the `f_i` have locally integrable
  weak gradients. Then the entropy production is zero if and only if the `f_i` are common
  Maxwellians. Route: the integrand is `α_ij|z|²` times the square of the component of `D_ij`
  orthogonal to `z`, divided by `f_i f_j`; where `f_i(v)f_j(w) = 0` the drift is zero almost
  everywhere, because a weak gradient vanishes almost everywhere on the zero set of the function
  (Tau Ceti `TauCeti.W1p.gradient_ae_eq_zero_on_level_set`, on balls with `p = 1`); §2.6.
- The kernels of pairs that `r` does not relate are arbitrary: they may be zero, and the converse
  holds for them.

For one species in three dimensions the first statement is the H-theorem's characterization of
equilibrium, Chapman–Cowling §4.1, p. 68, (4.1, 5)–(4.1, 9), where `log f` is treated as a
summational invariant.

**Checks.**

- Two species with `r` relating each only to itself, and zero kernels otherwise: `r` is not
  connected, and Maxwellians with different temperatures have zero entropy production.
- Two species with `r` relating only `1` to `2`: zero entropy production forces both to be
  Maxwellian.
- `B(r, cos θ) = 1` for `θ < θ₀` and `0` otherwise, `0 < θ₀ < π`, satisfies the hypothesis, although
  it vanishes on a set of positive measure.
- Some positivity of the kernels is needed: for `B = 0` every density has zero entropy production.
- The indicator function `f = 1_{|v| ≤ 1}` has infinite entropy production for a positive Boltzmann
  kernel: there are collisions, of positive measure, with `f(v)f(w) = 1` and `f(v′)f(w′) = 0`.

*Needs:* §§2.5, 2.6, 3.1 and 3.2; Tau Ceti `TauCeti.W1p.gradient_ae_eq_zero_on_level_set`.

### 3.4 The H-functional

- **Differentiation of `H`.** Let `f(t, ·) > 0` be differentiable in `t` near `t₀` with
  `|(1 + log f)∂_t f|` bounded by a fixed integrable function, and `f(t₀) log f(t₀)` integrable.
  Then `H(f(t))` is differentiable at `t₀` with derivative `∫ (1 + log f)∂_t f`.
- **The H-theorem.** If moreover the `f_i` satisfy, at `t₀`, `∂_t f_i = Σ_j Q_ij` in the weak form
  of §3.1 or §3.2 tested with `1 + log f_i`, then `Σ_i H(f_i)` has derivative at `t₀` equal to minus
  the entropy production. For one species this applies to the classical solutions of
  FluidMechanicsAndKineticTheoryDictionary §§6.2 and 6.8 that satisfy the bounds.
- **Relative entropy.** Let the `f_i ≥ 0` have finite second moments and finite `H(f_i)`, and let
  `M_i` be the common Maxwellians with the densities `∫ f_i > 0`, the total momentum `Σ m_i ∫ v f_i`
  and the total energy `Σ m_i ∫ |v|² f_i` of the `f_i`. Then
  `Σ_i H(f_i) − Σ_i H(M_i) = Σ_i KL(f_i | M_i) ≥ 0`, with Mathlib's `InformationTheory.klDiv` of the
  measures with these densities. So the common Maxwellians are the unique minimizers of `Σ H(f_i)`
  for given densities, total momentum and total energy. Route: `log M_i` is a collision invariant of
  §2.2, so `Σ ∫ f_i log M_i = Σ ∫ M_i log M_i`.

**Checks.**

- The `M_i` exist: with `n_i = ∫ f_i`, the mean velocity is `u = Σ m_i∫v f_i / Σ m_i n_i` and
  `d Σ n_i/β = Σ m_i ∫ |v − u|² f_i > 0`.
- Two species of equal mass and density one in `d = 3`, Maxwellians at rest with temperatures `1`
  and `2`: the common temperature is `3/2`, and the relative entropy is
  `(3/2)(2 log(3/2) − log 2) ≈ 0.176675`.
- For one species with prescribed covariance in place of the energy, the minimizer is the Gaussian
  of that covariance, which is DifferentialEntropyAndEntropyPower §1.3.

*Needs:* §§2.2, 3.1, 3.2 and 3.3; FluidMechanicsAndKineticTheoryDictionary §§6.2 and 6.8; Mathlib
`InformationTheory.klDiv`, `InformationTheory.klDiv_eq_zero_iff`,
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`.

## Layer 4: linearized collision operators

### 4.1 The quadratic forms

Let `M_i` be common Maxwellians, and write a perturbation as `f_i = M_i(1 + εh_i)`.

- **The Boltzmann form** (`boltzmannForm`), defined for measurable `h_i` and with values in
  `[0, ∞]`: `𝓔(h, h) = ¼ Σ_ij ∫∫∫ B_ij M_i(v)M_j(w)(h_i(v′) + h_j(w′) − h_i(v) − h_j(w))² dσ dw dv`.
- **The Landau form** (`landauForm`), defined for weakly differentiable `h_i` with gradients `G_i`:
  `𝓔(h, h) = ½ Σ_ij ∫∫ M_i(v)M_j(w)⟨η_ij, a_ij(v − w)η_ij⟩ dw dv`, `η_ij = G_i(v)/m_i − G_j(w)/m_j`.
- **Linearization.** For `h_i` bounded, in the Boltzmann case with `∫∫∫ B_ij M_i M_j < ∞`, and in
  the Landau case for `h_i ∈ C¹` with `h_i` and `∇h_i` of polynomial growth and weights as in §3.1,
  the collision terms of `M_i(1 + εh_i)`, tested with functions `k_i` of the same class, are
  `−ε𝓔(h, k)` plus a term in `ε²`, where `𝓔(h, k)` is the symmetric bilinear form of `𝓔`. The term
  in `ε²` is the collision term of the densities `M_i h_i`.
- **Hilbert space.** On `H = ⊕_i L²(M_i dv)` the set where `𝓔` is finite is a subspace, and with the
  norm `(‖h‖² + 𝓔(h, h))^(1/2)` it is complete. For the Landau form, taken on the weakly
  differentiable `h`, this is stated for weights `α_ii` that are bounded below by positive constants
  on compact subsets of `(0, ∞)`. Route: Fatou's lemma along an almost everywhere convergent
  subsequence for Boltzmann; for Landau, the components of `η_ij` orthogonal to `v − w` converge in
  `L²` on bounded sets away from `v = w`, and integration against functions of `w` shows that the
  limit has a locally integrable weak gradient.
- **Symmetry.** If all `M_i` have mean velocity `0`, both forms are invariant under `h ↦ h ∘ R` for
  `R ∈ O(d)`. In particular even and odd functions are orthogonal for them.

**Checks.**

- The forms are the second-order terms of the entropy production: replacing `f_i` by `M_i(1 + εh_i)`
  in the entropy productions of §§3.1 and 3.2 gives `ε²𝓔(h, h) + O(ε³)` for bounded `h_i` with
  bounded gradients, when `∫∫∫ B_ij M_i M_j < ∞`.
- For one species with `m = 1` the forms are `D^{Bo}` and `D^{La}` of Baranger–Mouhot, pp. 2–3.

*Needs:* §§2.1, 3.1 and 3.2; HardSphereDynamicsAndKineticLimits §9.7;
FluidMechanicsAndKineticTheoryDictionary §§6.1, 6.4, 6.5 and 6.8; Mathlib `MeasureTheory.Lp`.

### 4.2 The kernel

Let `d ≥ 2`, let the `M_i` be positive and measurable, and let the kernels and the relation `r` be
as in §3.3.

- **Boltzmann** (`boltzmannForm_eq_zero_iff`). For measurable `h_i`, `𝓔(h, h) = 0` if and only if
  `(h_i)` is almost everywhere a collision invariant of §2.2. This is §2.4. For one species in three
  dimensions it is Chapman–Cowling §4.41, p. 84, (4.41, 3)–(4.41, 4).
- **Landau** (`landauForm_eq_zero_iff`). The same for weakly differentiable `h_i`. This is §2.3.
- So for common Maxwellians the kernel `N` of `𝓔` in `H` has dimension `|ι| + d + 1`.

**Checks.**

- The kernel does not depend on the interaction or on the densities `ρ_i`, only on the masses.
- For two species with `r` relating each only to itself, and zero kernels otherwise, the kernel for
  `d = 3` has dimension `10`, not `6`.

*Needs:* §§2.2, 2.3, 2.4 and 4.1.

### 4.3 Maxwell molecules: diagonalization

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

**Checks.**

- Invariants: `λ_{0,0} = λ_{0,1} = λ_{1,0} = 0`, since `cos² + sin² = 1`.
- `λ_{0,2} = (d/(2(d − 1))) ∫ b sin²θ dσ` and `λ_{1,1} = λ_{2,0} = ½ ∫ b sin²θ dσ`. For `d = 3` and
  `∫ b dσ = 1`, `b` constant, these are `1/2`, `1/3` and `1/3`, and `λ_{0,3} = 3/4`.
- The ratio `λ_{1,1}/λ_{0,2} = (d − 1)/d` is `2/3` for `d = 3` for both operators, `8/12` for
  Landau: this is the Prandtl number `2/3` of a monatomic gas of Maxwell molecules.
- Landau, `d = 3`: `λ^L_{0,2} = 12`, `λ^L_{1,1} = λ^L_{2,0} = 8`, `λ^L_{0,3} = 18`,
  `λ^L_{1,2} = 14`. The general formula would give `10` at `(0, 2)`: the term of `∇h(w)` adds `2`.

*Needs:* §4.1; FluidMechanicsAndKineticTheoryDictionary §§6.1 and 6.4;
HermiteExpansionsInPolarCoordinates §§2.2 and 3.2; LaguerreJacobi §1.2;
SpecialFunctionsHigherSpheres §§2.2, 3.1, 3.3 and 4.3; Mathlib `fourierIntegral_gaussian`,
`Polynomial.hermite`.

### 4.4 Maxwell molecules: the spectral gap

One species of unit mass and density, any `β > 0` and `u`; `h ∈ L²(M)` orthogonal to `1`,
`v_1, …, v_d` and `|v|²` (`IsOrthogonalPerturbation`).

- **Boltzmann** (`boltzmannForm_gap_maxwellMolecules`). For every measurable `b ≥ 0`, with or
  without cutoff, `½ ∫ (1 − ⟨e, σ⟩²)b(⟨e, σ⟩) dσ · ‖h‖² ≤ 𝓔(h, h)`, with `e` any unit vector. The
  constant is attained on `𝓗_{1,1}` and on `𝓗_{2,0}`, and it is finite exactly under the finite
  momentum-transfer condition of FluidMechanicsAndKineticTheoryDictionary §6.3. Route, with cutoff:
  with `C = cos(θ/2)`, `S = sin(θ/2)`, `1 − C⁴ − S⁴ = ½ sin²θ`, and
  `C^kP_l(C) + S^kP_l(S) ≤ C⁴ + S⁴` for `k ≥ 4` by `P_l ≤ 1`, for `(k, l) = (3, 1)` with equality,
  for `(3, 3)` because `P_3(x) = ((d + 2)x³ − 3x)/(d − 1) ≤ x` on `[0, 1]`, and for `(2, 2)` by the
  value of §4.3. In general truncate `b` and use monotone convergence.
- **Landau** (`landauForm_gap_maxwellMolecules`). For `α = 1`, `4(d − 1)‖h‖² ≤ 𝓔(h, h)` for weakly
  differentiable `h`, with equality on `𝓗_{1,1}` and `𝓗_{2,0}`. Route:
  `𝓔(h, h) = ½ Σ_{a<b} ‖Λ_ab H‖²` in `L²(M ⊗ M)`, with `H(v, w) = h(v) + h(w)` and
  `Λ_ab = z_a D_b − z_b D_a`, `D = ∇_v − ∇_w`. Each `Λ_ab` is skew and maps Hermite polynomials of
  degree `k` on `E × E` to such polynomials, so the form is the sum of its values on the components
  of `h` of each degree, whether or not it is finite; §4.3 gives these values.

**Checks.**

- `d = 3`, `b = 1/(4π)`: the gap is `1/3`. For Landau in `d = 2` and `d = 3` it is `4` and `8`.
- The gap does not depend on `β`: `α = 1` makes `a` quadratic in the velocity, which compensates two
  derivatives.
- For a density `ρ` both constants are multiplied by `ρ`.
- The orthogonality is needed: `h = |v|²` has `𝓔(h, h) = 0`.

*Needs:* §§4.1 and 4.3; FluidMechanicsAndKineticTheoryDictionary §6.3.

### 4.5 Hard potentials

One species, as in §4.4.

- **Boltzmann** (`boltzmannForm_gap_hardPotentials`). Let `B(r, cos θ) = Φ(r)b(cos θ)`, with
  `Φ(r) ≥ c₀ > 0` for `r ≥ R` and `inf_{σ₁,σ₂} ∫ min(b(⟨σ₁, σ⟩), b(⟨σ₂, σ⟩)) dσ ≥ κ > 0`. Then there
  is `c > 0`, depending on `d, β, R, c₀` and `κ` only, with `c‖h‖² ≤ 𝓔(h, h)` for `h` orthogonal to
  the invariants (Baranger–Mouhot, Theorem 1.1, p. 6, with (1.1)–(1.3), p. 3, for `β = 2`; a
  dilation of the velocity gives every `β`). The proof there first replaces `b` by a constant by
  passing through an intermediate direction, where `κ` enters, and then compares with the form for
  `B = 1` by passing through an intermediate collision of large relative velocity; the gap of the
  latter is §4.4.
- **Landau.** Let `α(r) ≥ c₀ > 0` for `r ≥ R`. Then there is `c > 0`, depending on `d, β, R` and
  `c₀` only, with `c‖h‖² ≤ 𝓔(h, h)` for weakly differentiable `h` orthogonal to the invariants
  (Baranger–Mouhot, Theorem 1.2, p. 7). Route, different from the one there: it follows from the
  Boltzmann case with `b = 1` and `Φ = c₀1_{r ≥ R}`, since
  `𝓔_{Φb}(h, h) ≤ (1/(8(d − 1))) ∫ bθ² dσ · 𝓔(h, h)`, where `𝓔_{Φb}` is the Boltzmann form and `𝓔`
  the Landau form. For the inequality fix the centre of mass and `r = |v − w|`. Then
  `H(σ) = h(v) + h(w)` is a function on the sphere, `|∇H|² = (r²/4)|Π(∇h(v) − ∇h(w))|²`, with `Π`
  the projection orthogonal to `σ`, and `∫ (H(σ) − H(k))²` over the pairs at the angle `θ` is at
  most `θ²/(d − 1)` times that of `|∇H|²`, by integration along great circles.

**Checks.**

- Hard spheres in `d = 3`, `B = r/4` in FluidMechanicsAndKineticTheoryDictionary §6.1, satisfy the
  hypotheses with `b` constant.
- `Φ` may vanish near `r = 0`, but a bound from below only near `r = 0` does not suffice: for the
  Landau form this is §4.6, and for the Boltzmann form see Baranger–Mouhot, p. 5.
- The infimum condition excludes angular kernels supported near `θ = 0`.
- The inequality between the two forms for `d = 3`, `R = 0` and `c₀ = 1`:
  `∫ θ² dσ = 2π(π² − 4) ≈ 36.88`. On `𝓗_{2,0}` the forms are `4π/3 ≈ 4.19` and `8` times `‖h‖²`, by
  §4.4, and `4.19 ≤ (36.88/16) · 8 ≈ 18.4`.

*Needs:* §§4.1 and 4.4; FluidMechanicsAndKineticTheoryDictionary §§6.1 and 6.4.

### 4.6 Soft potentials and Coulomb interactions

One species, as in §4.4; `⟨v⟩ = (1 + |v|²)^(1/2)`.

- **Weighted coercivity, Boltzmann.** Let `B = Φb` with `C r^γ ≤ Φ(r) ≤ C′r^γ`, `C, C′ > 0`,
  `γ ∈ (−d, 1]`, and `b` as in §4.5. Then there is `c > 0` with `c‖⟨v⟩^{γ/2}(h − Πh)‖² ≤ 𝓔(h, h)`
  for every `h` in the domain of the linearized operator, with `Π` the orthogonal projection of
  `L²(M)` onto the collision invariants (Mouhot, Theorem 1.1, p. 8, with (1.1)–(1.3), p. 5).
- **Weighted coercivity, Landau.** Let `C r^γ ≤ α(r) ≤ C′r^γ` with `γ ∈ [−d, 1]`. Then there is
  `c > 0` with `c(‖⟨v⟩^{γ/2}(h − Πh)‖² + ‖⟨v⟩^{γ/2}∇(h − Πh)‖² + ‖⟨v⟩^{1+γ/2}(h − Πh)‖²) ≤ 𝓔(h, h)`
  for `h` in the domain of the linearized operator (Mouhot, Theorem 1.3, p. 10). It holds for the
  Coulomb interaction, `d = 3`, `γ = −3`, with the weight `⟨v⟩^{−1/2}` in the last term.
- **No spectral gap.** For the Landau form with `α(r) = r^γ`, `−d ≤ γ < −2`, there is no `c > 0`
  with `c‖h‖² ≤ 𝓔(h, h)` for all `h` orthogonal to the invariants. Route: for a smooth bump `χ` let
  `h_R(v) = M(v)^{−1/2}χ(v − Re₁)`, corrected by its projection on the invariants, which tends to
  zero. Then `‖h_R‖` tends to a positive constant and `𝓔(h_R, h_R) = O(R^{γ+2})`, since `∇h_R` has
  radial size `R` and transverse size `1` relative to `M^{−1/2}`, and the coefficient
  `∫ a(v − w)M(w) dw` has radial size `R^γ` and transverse size `R^{γ+2}`.

**Checks.**

- `d = 3`, Coulomb, `β = 1`: at `|v| = 12` the transverse and radial eigenvalues of
  `∫ a(v − w)M(w) dw` are close to `1/|v|` and `2/|v|³`; so `𝓔(h_R, h_R)` is of order `1/R`.
- For `γ = 0` the weights in the Landau estimate are `1` and `⟨v⟩`, stronger than §4.4 but without
  the sharp constant.
- For `γ ≥ −2` the weight `⟨v⟩^{1+γ/2}` is at least `1`, and the estimate contains a spectral gap.

*Needs:* §§4.1, 4.4 and 4.5; FluidMechanicsAndKineticTheoryDictionary §§6.1 and 6.4.

## Layer 5: coercive forms with a skew part

`V` is a real Hilbert space, `A` and `M` are bounded bilinear forms on `V`, `A` is symmetric and
coercive (Mathlib `IsCoercive`), and `M` is skew, `M(x, x) = 0`. Then `A + M` is coercive with the
constant of `A`.

### 5.1 The response operator

For a coercive form `B` define `response B : V → V` by `B(response B b, y) = ⟨b, y⟩` for all `y`; it
is the inverse of Mathlib's Lax–Milgram equivalence `IsCoercive.continuousLinearEquivOfBilin`.

- If `c‖x‖² ≤ B(x, x)`, then `‖response B b‖ ≤ ‖b‖/c`, and `⟨b, response B b⟩ ≥ c‖response B b‖²`,
  which is positive for `b ≠ 0`.
- **Dissipation.** For `x = response (A + M) b`, `⟨b, x⟩ = A(x, x)`: the skew part does not
  contribute.
- **Continuity.** `B ↦ response B` is continuous on coercive forms, and
  `response B₁ − response B₂ = response B₁ (B₂ − B₁) response B₂` with the forms read as operators.

**Checks.**

- `V = ℝ²`, `A = λ⟨·, ·⟩`, `M(x, y) = Ω⟨Jx, y⟩`: the response is `(λ − ΩJ)/(λ² + Ω²)`.
- For `λ = 0` and `Ω ≠ 0` the form is not coercive although its operator is invertible.

*Needs:* Mathlib `IsCoercive`, `IsCoercive.continuousLinearEquivOfBilin`.

### 5.2 Reciprocity

- **Reciprocity** (`inner_response_flip`). For a coercive `B` and `B^†(x, y) = B(y, x)`,
  `⟨a, response B b⟩ = ⟨b, response B^† a⟩`. For `B = A + M`, `B^† = A − M`: the coefficients
  `T_ij(M) = ⟨b_i, response (A + M) b_j⟩` satisfy the Onsager relation `T_ij(M) = T_ji(−M)`.
- **Parity.** Let `R` be a linear isometric involution of `V` that leaves `A` and `M` invariant, and
  let `R b_i = ε_i b_i` with `ε_i = ±1`. Then `T_ij = ε_i ε_j T_ij`, so coefficients between sources
  of opposite parity vanish.
- **Casimir's relation.** Let `R` leave `A` invariant and `M(Rx, Ry) = −M(x, y)`, with
  `R b_i = ε_i b_i`. Then `T_ij(M) = ε_i ε_j T_ij(−M) = ε_i ε_j T_ji(M)`.

Onsager's principle for the thermal conductivity and the viscosity of a gas is Lifshitz–Pitaevskii
§9, pp. 27–28; in a magnetic field it is their (13.11) and (13.16), §13, pp. 44–45.

**Checks.**

- In §5.1's first Check, `T_12(Ω) = −T_12(−Ω) = T_21(−Ω)`.
- If `M ≠ 0` then `T` is not symmetric in general: `T_12 = Ω/(λ² + Ω²) = −T_21` there.

*Needs:* §5.1; Mathlib `ContinuousLinearMap.flip`.

### 5.3 The effect of the skew part and the variational principle

- **Monotonicity** (`inner_response_add_le`). `⟨b, response (A + M) b⟩ ≤ ⟨b, response A b⟩`. Route:
  for `x = response (A + M) b`, `⟨b, x⟩² ≤ ⟨b, response A b⟩ A(x, x)` by the Cauchy–Schwarz
  inequality of `A`, and `A(x, x) = ⟨b, x⟩`. Equality holds if and only if `M(response A b, ·) = 0`.
- **The maximum principle** (`isGreatest_inner_response`). For `x ∈ V` let `y(x)` be the vector with
  `A(y(x), ·) = M(x, ·)`. Then `⟨b, response (A + M) b⟩` is the greatest value of
  `2⟨b, x⟩ − A(x, x) − A(y(x), y(x))`, attained at `x = ½(response (A + M) b + response (A − M) b)`.
  Route: as operators, the symmetric part of `(A + M)^{−1}` is
  `(A + M)^{−1}A(A − M)^{−1} = (A − MA^{−1}M)^{−1}`, the inverse of the coercive symmetric operator
  of the quadratic form `A(x, x) + A(y(x), y(x))`.
- **No skew part.** For `M = 0` it is the principle that the exact solution maximizes
  `2⟨b, x⟩ − A(x, x)`, used for transport coefficients in Lifshitz–Pitaevskii §10, pp. 33–34. Each
  trial vector `x` gives the lower bound `⟨b, x⟩²/A(x, x)`.

**Checks.**

- In §5.1's first Check the values are `λ/(λ² + Ω²) ≤ 1/λ`, and the quadratic form of the principle
  is `(λ + Ω²/λ)|x|²`.
- Off-diagonal coefficients are not lowered: `T_12` is `0` for `Ω = 0` and not for `Ω ≠ 0`.

*Needs:* §§5.1 and 5.2.

### 5.4 Constraints and subspaces

- **Degenerate forms.** Let `A` be symmetric and nonnegative and coercive on a closed subspace `U`,
  and `M` skew. For `b ∈ V` there is a unique `x ∈ U` with `(A + M)(x, y) = ⟨b, y⟩` for all `y ∈ U`,
  and Layer 5 applies to the forms restricted to `U`. If `U = N^⊥` with `N = ker A` and
  `M(N, U) = 0`, then for `b ∈ U` the equation holds for all `y ∈ V`, and it has no solution in `V`
  for `b ∉ U` when `M(N, V) = 0`.
- **Nested subspaces, no skew part.** For closed subspaces `U₁ ⊆ U₂` with solutions `x₁`, `x₂` of
  the equation for `M = 0`, `⟨b, x₂⟩ − ⟨b, x₁⟩ = A(x₂ − x₁, x₂ − x₁) ≥ 0`. So the lower bounds
  increase with the trial space, with equality exactly if `x₂ ∈ U₁`.
- **Elimination.** For `U = U₁ ⊕ U₂` finite-dimensional and `B = A + M` on `U`, elimination of the
  component in `U₂` gives a coercive form on `U₁`, the Schur complement, whose symmetric part is at
  least the Schur complement of `A`.

**Checks.**

- *With a skew part the bounds are not monotone.* On `ℝ²` with `A` the identity,
  `M(x, y) = 2⟨Jx, y⟩` and `b = e₁`, the coefficient is `1` for the subspace `ℝe₁` and `1/5` for
  `ℝ²`.
- Elimination, same example: the Schur complement on `ℝe₁` is `1 + 4 = 5`, while that of `A` is `1`.

*Needs:* §§5.1 and 5.3; GalerkinMethodsAndLagrangeFiniteElements §1.1; Mathlib `Matrix.PosDef`,
`Submodule.orthogonal`.

### 5.5 Relaxation to the response

- Let `c‖x‖² ≤ A(x, x)`, let `ε > 0`, and let `x : [0, ∞) → V` be differentiable with
  `ε⟨x′(t), y⟩ = ⟨b(t), y⟩ − (A + M)(x(t), y)` for all `y`. If `b` is constant,
  `‖x(t) − x̄‖ ≤ e^{−ct/ε}‖x(0) − x̄‖` with `x̄ = response (A + M) b`. If
  `x̄(t) = response (A + M) b(t)` is differentiable with `‖x̄′(t)‖ ≤ K`, then
  `‖x(t) − x̄(t)‖ ≤ e^{−ct/ε}‖x(0) − x̄(0)‖ + εK/c`. Route: differentiate `‖x − x̄‖²` and use
  Grönwall's inequality.

**Checks.**

- `V = ℝ`, `A = c`, `b(t) = ct`: `x̄(t) = t`, `K = 1`, and the solution with `x(0) = 0` is
  `t − (ε/c)(1 − e^{−ct/ε})`, which approaches the bound `ε/c`.
- The rate does not depend on `M`.

*Needs:* §5.1; Mathlib `gronwallBound`.

## Layer 6: rotations and transport coefficients

### 6.1 Maps of vectors

- **Rotations about an axis in `ℝ³`** (`commute_rotations_iff`). For a unit vector `e`, a linear map
  `L` of `ℝ³` commutes with every rotation that fixes `e` if and only if
  `Lv = κ₀⟨e, v⟩e + κ₁(v − ⟨e, v⟩e) + κ₂ e × v` for numbers `κ_i`, which are unique.
- **All rotations.** For `d ≥ 3` a linear map of `ℝ^d` that commutes with `SO(d)` is a multiple of
  the identity; for `d = 2` it is `κ₁ + κ₂J`; for every `d ≥ 1` a linear map that commutes with
  `O(d)` is a multiple of the identity.
- **An axis in higher dimension.** For `d ≥ 4` the maps that commute with the rotations that fix `e`
  are `κ₀P + κ₁(1 − P)`, `P` the projection onto `ℝe`.

**Checks.**

- For `d = 2` and a fixed `e` the only rotation is the identity, and every map commutes: this is why
  `d ≥ 3`.
- Adding the reflections that fix `e` removes `κ₂`.

*Needs:* Mathlib `LinearIsometryEquiv`, `crossProduct`.

### 6.2 Maps of symmetric trace-free matrices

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

**Checks.**

- `e = (0, 0, 1)`: `W₀` is `W₃₃` times `diag(−1/2, −1/2, 1)`, `W₁` contains `W₁₃` and `W₂₃`, and
  `W₂` contains `W₁₂` and `(W₁₁ − W₂₂)/2`.
- The matrix `KW₁` alone is not symmetric; `KW₂` is.
- For `d = 2` the extra map is `W ↦ JW`, whose coefficient is the odd, or Hall, viscosity.

*Needs:* §6.1; Mathlib `Matrix.specialOrthogonalGroup`, `Matrix.trace`.

### 6.3 The response to equivariant sources

Let a group `G` act on `V` by linear isometries that leave `A` and `M` invariant, let `S` be a
finite-dimensional real inner product space on which `G` acts by isometries, and let `s : S → V` be
linear and equivariant. The *transport tensor* `T(M) : S → S` is given by
`⟨p, T(M)q⟩ = ⟨s(p), response (A + M) s(q)⟩`.

- `T(M)` commutes with `G`, `T(−M)` is its transpose, `⟨p, T(M)p⟩ ≥ 0`, and
  `⟨p, T(M)p⟩ ≤ ⟨p, T(0)p⟩`.
- **Vectors.** For `S = ℝ³` and `G` the rotations about `e`, `T(M)` has the form of §6.1 with
  `0 ≤ κ_i(M) ≤ κ_i(0)` for `i = 0, 1`, `κ₀` and `κ₁` even and `κ₂` odd under `M ↦ −M`.
- **Trace-free matrices.** For `S` the symmetric trace-free matrices, `T(M)` has the form of §6.2
  with `0 ≤ η_i(M) ≤ η_i(0)` for `i = 0, 1, 2`, these even and `η₃, η₄` odd under `M ↦ −M`.
- **Isotropic `A`.** If `A` and `s` are equivariant for all of `SO(3)`, then `κ₀(0) = κ₁(0)`,
  `κ₂(0) = 0` and `η₀(0) = η₁(0) = η₂(0)`, `η₃(0) = η₄(0) = 0`.
- **The coefficients along the axis.** If moreover `M(x, ·) = 0` for every `x ∈ V` fixed by the
  rotations about `e`, then `κ₀(M) = κ₀(0)` and `η₀(M) = η₀(0)`: `response A s(e)` is fixed by these
  rotations, so it also solves the equation with `M`.

**Checks.**

- `V = S = ℝ³`, `A = λ`, `M(x, y) = Ω⟨e × x, y⟩`, `s` the identity: `κ₀ = 1/λ`, `κ₁ = λ/(λ² + Ω²)`,
  `κ₂ = −Ω/(λ² + Ω²)`.
- `V = S` the trace-free matrices, `M(W, W′) = Ω tr((KW − WK)W′)`: `η₀ = 1/λ`, `η₁ = λ/(λ² + Ω²)`,
  `η₂ = λ/(λ² + 4Ω²)`, `η₃ = −Ω/(λ² + Ω²)`, `η₄ = −2Ω/(λ² + 4Ω²)`. For `λ = 12`, `Ω = 5`:
  `η₁ = 12/169`, `η₂ = 12/244`, `η₃ = −5/169`, `η₄ = −10/244`.

*Needs:* §§5.1–5.3, 6.1 and 6.2.

### 6.4 The linearized operators with a rotation term

One species in `d = 3`, `m = 1`, with Maxwellian `M_β` of density `ρ` and `u = 0`, `T = 1/β`, and a
linearized collision form `𝓔` with a spectral gap on the orthogonal complement `U` of the invariants
in `L²(M_β)`: Maxwell molecules with the finite momentum-transfer condition, or the hard potentials
of §4.5. Let `𝒱` be the Hilbert space of `h ∈ U` with `𝓔(h, h) < ∞`, with the form `𝓔` as inner
product (§4.1).

- **Sources.** For `p ∈ ℝ³` let `s(p)(v) = (|v|²/(2T) − 5/2)⟨p, v⟩`, and for a symmetric trace-free
  `W` let `s(W)(v) = ⟨v, Wv⟩`. They are orthogonal to the invariants, equivariant under `O(3)`, with
  `‖s(p)‖² = (5/2)ρT|p|²` and `‖s(W)‖² = 2ρT² tr W²`.
- **The rotation term.** For a unit vector `e` and a real `Ω`, `(𝓜h)(v) = Ω⟨v × e, ∇h(v)⟩` is skew
  in `L²(M_β)`, annihilates functions of `|v|` and `⟨e, v⟩`, commutes with rotations about `e`, and
  takes `g(|v|)⟨p, v⟩` to `Ωg(|v|)⟨e × p, v⟩` and `g(|v|)⟨v, Wv⟩` to `Ωg(|v|)⟨v, (KW − WK)v⟩`.
- **Reduction to one harmonic degree.** For `l = 1, 2` the functions `g(|v|)Y(v)` in `𝒱`, `Y`
  harmonic of degree `l`, form a closed subspace `𝒱_l`, orthogonal for `𝓔` to its complement in `𝒱`,
  on which `𝓜` is bounded in `L²(M_β)` by `l|Ω|`; by the spectral gap the form `⟨𝓜h, k⟩` is bounded
  on `𝒱_l`. So §§5.1–6.3 apply on `𝒱_l`, and the response solves `𝓔(x, k) + ⟨𝓜x, k⟩ = ⟨s, k⟩` for
  every `k ∈ 𝒱` for which the second term is defined.
- **The coefficients.** The response to the sources `s(p)` has the three coefficients `κ_∥ = κ₀`,
  `κ_⊥ = κ₁`, `κ_∧ = κ₂` of §6.1, and the response to the sources `s(W)` the five coefficients
  `η₀, …, η₄` of §6.2, with the signs, parities, bounds and values along the axis of §6.3. For
  `Ω = 0` there is one coefficient of each kind.
- **Lower bounds.** For `Ω = 0` and every `h ∈ 𝒱` with `h ≠ 0`, `⟨p, κ(0)p⟩ ≥ ⟨s(p), h⟩²/𝓔(h, h)`;
  the choice `h = s(p)`, when `𝓔(s(p), s(p)) < ∞`, is the first Sonine approximation, and nested
  trial spaces give increasing bounds (§5.4). The same holds for the sources `s(W)`.
- **Maxwell molecules.** `s(p) ∈ 𝓗_{1,1}` and `s(W) ∈ 𝓗_{0,2}` for `ρ = β = 1`, so with
  `λ_κ = ρλ_{1,1}` and `λ_η = ρλ_{0,2}` from §4.3 the coefficients are those of §6.3's Checks, with
  `λ = λ_κ` times `(5/2)ρT` for `s(p)` and `λ = λ_η` times `2ρT²` for `s(W)`.

For a gas of charged particles in a magnetic field along `e`, `Ω` is the gyrofrequency, and the heat
conductivities and viscosities are fixed multiples of these coefficients, given by the moments of
the heat flux and the stress; the correspondence is Lifshitz–Pitaevskii §9, p. 28, (9.5)–(9.6), and
§13, pp. 44–46.

**Checks.**

- `s(p)` is orthogonal to `⟨p, v⟩`: `E[(|v|²/(2T) − 5/2)v₁²] = 0`, since `E[|v|²v₁²] = 5T²`. With
  `3/2` in place of `5/2` it is not.
- Landau with `α = 1`, `ρ = T = 1`: `κ_⊥ = (5/2) · 8/(64 + Ω²)`, `η₁ = 2 · 12/(144 + Ω²)`,
  `η₂ = 2 · 12/(144 + 4Ω²)`.
- As `Ω → ∞` for Maxwell molecules, `κ_∧ ~ −(5/2)ρT/Ω` does not depend on the collisions, and `κ_⊥`
  decays as `Ω^{−2}`.
- For the Coulomb interaction `𝓔` has no spectral gap (§4.6), and this section does not apply to it
  on all of `𝒱`; on a finite-dimensional space of polynomials orthogonal to the invariants Layer 5
  applies, by §4.2.

*Needs:* §§4.1–4.5, 5.1–5.4 and 6.1–6.3; SpecialFunctionsHigherSpheres §2.2; Mathlib `crossProduct`.

## Worked examples

1. **Two species with only mutual collisions.** Electrons and ions, with masses `m_e ≠ m_i`, Coulomb
   weights and `r` relating only the two different species: the invariants (§2.3), the equality case
   (§3.3) and the kernel (§4.2), of dimension `6` in `d = 3`.
2. **Hard spheres in `d = 3`.** The kernel `r/4`: the equality case for integrable densities (§3.3),
   the spectral gap (§4.5), and one conductivity and one viscosity with their first Sonine bounds
   (§6.4).
3. **Maxwell molecules with a rotation term.** The eight coefficients of §6.4 in closed form.

## Downstream consumers

- A roadmap on the Boltzmann equation, which HardSphereDynamicsAndKineticLimits names as the
  consumer of its §10.2, uses §§2.4 and 3.3 to identify equilibria.
- A roadmap on the Landau equation uses §§3.1, 3.3 and 4.6.
- KineticHypocoercivity's abstract theorem takes a microscopic spectral gap as hypothesis, which
  §§4.4 and 4.5 supply for linearized Boltzmann and Landau operators.
- A roadmap on the hydrodynamic limits of kinetic equations uses Layers 4 to 6 for the transport
  coefficients.

## Scope and ownership

Owned here: maps with parallel increments, for all pairs, almost all pairs and families; the elastic
collision map for unequal masses; the space of collision invariants of several species and its
characterization; densities with invariant products and with parallel Landau drift; the Boltzmann
and Landau operators of several species in weak form, their entropy production, the H-theorem and
its equality case; the quadratic forms of the linearized operators, their kernels, their
diagonalization for Maxwell molecules and their coercivity; the response of a coercive form with a
skew part, with reciprocity, monotonicity and the maximum principle; the linear maps of vectors and
of symmetric trace-free matrices that commute with the rotations about an axis; transport tensors of
equivariant sources, and those of the linearized operators with a rotation term.

Boundaries with other roadmaps:

- HardSphereDynamicsAndKineticLimits owns the elastic collision of equal masses (§2.1), the pre- and
  post-collisional change of variables (§2.2), Maxwellians of unit particle mass (§§9.1 and 9.7),
  the hard-sphere operator with its weak form, and the fact that the elements of the span of
  `1, v_i, |v|²` are invariants (§§10.2 and 10.6). The converse, stated there as work for another
  roadmap, is §2.4 here.
- FluidMechanicsAndKineticTheoryDictionary owns the one-species operators for general kernels:
  collision kernels, the bilinear Boltzmann operator and its weak form (§6.1), the homogeneous
  equation (§6.2), the finite momentum-transfer condition (§6.3), the Landau kernel (§6.4), the
  linearized Boltzmann operator about a general background (§6.5) and the Landau equation (§6.8). It
  states no H-theorem and no property of the linearized operator beyond its adjoint. The operators
  of several species here reduce to its operators for one species.
- KineticHypocoercivity owns the passage from microscopic coercivity to exponential decay for
  spatially inhomogeneous equations. No spatial variable occurs here.
- GalerkinMethodsAndLagrangeFiniteElements (Layer 1) and MixedAndNonconformingFiniteElements (Layer
  1) own discrete well-posedness, quasi-optimality and saddle-point problems. §5.4 concerns the
  value `⟨b, x⟩` and the skew part only.
- DifferentialEntropyAndEntropyPower §1.3 owns the maximum of the differential entropy for a given
  covariance. §3.4 concerns several species with given total momentum and energy.
- EllipticSystemsAndElasticity (§4.1) owns the isotropic elasticity tensor, and
  QuasilinearHyperbolicSystems (§9.1) a characterization of isotropic tensors. §6.2 concerns the
  symmetry about an axis; its isotropic case in dimension `d` is the limit case of the same
  argument.
- HermiteExpansionsInPolarCoordinates owns the polar basis of the Gaussian `L²` (§2.2) and its
  Fourier transform (§3.2). §4.3 owns the diagonalization of the collision operators.
- SpecialFunctionsHigherSpheres owns spherical harmonics, zonal polynomials and the Funk–Hecke
  formula in every dimension.
- QuantumFoundations (§0.1) owns the fundamental theorem of projective geometry. The theorems of
  Layer 1 concern maps that preserve the direction of each difference, without injectivity and
  almost everywhere, and do not follow from it.

Not treated: the Cauchy problem for the Boltzmann and Landau equations, rates of convergence to
equilibrium for the nonlinear equations, hydrodynamic limits, spatial inhomogeneity and boundary
conditions, inelastic and quantum collisions, and internal degrees of freedom.

## Exact supplier contracts

### From Mathlib

- `LinearMap.exists_mem_center_apply_eq_smul_of_forall_notLinearIndependent`: the linear case of
  §1.1.
- `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.addHaar_affineSubspace`,
  `MeasureTheory.Measure.toSphere`, `MeasureTheory.convolution`, `MeasureTheory.TendstoInMeasure`.
- `Relation.EqvGen`: the connection hypothesis.
- `fourierIntegral_gaussian`, with the Fourier transform of integrable functions and its inversion:
  §§2.4, 2.5 and 4.3.
- `InformationTheory.klDiv` and `InformationTheory.klDiv_eq_zero_iff`: §3.4.
- `IsCoercive` and `IsCoercive.continuousLinearEquivOfBilin`: Layer 5.
- `crossProduct`, `Matrix.specialOrthogonalGroup`, `LinearIsometryEquiv`: Layer 6.

### From Tau Ceti

- `TauCeti.HasWeakFDerivOn`: weak derivatives on open sets;
  `TauCeti.HasWeakFDerivOn.exists_ae_eq_const`: a function with zero weak derivative on a connected
  open set is almost everywhere constant (§2.3); `TauCeti.W1p.gradient_ae_eq_zero_on_level_set`: a
  weak gradient vanishes almost everywhere on a level set of the function (§3.3).

### From TauCetiRoadmap.HardSphereDynamicsAndKineticLimits

- §§2.1 and 2.2: the collision map for equal masses and the change of variables, generalized in
  §2.1.
- §9.7: Maxwellians of every mass.

### From TauCetiRoadmap.FluidMechanicsAndKineticTheoryDictionary

- §6.1: collision kernels and the bilinear operator; §6.2: classical solutions; §6.3: the finite
  momentum-transfer condition; §6.4: `landauKernel`, of which `Suggested.lean` has a copy; §6.5: the
  linearized Boltzmann operator; §6.8: the Landau equation.

### From TauCetiRoadmap.SpecialFunctionsHigherSpheres

- §2.2: the decomposition of `L²` of the sphere into harmonics, irreducible under rotations; §3.1:
  zonal polynomials; §4.1: the bound `|P_l| ≤ 1`; §3.3: the zonal harmonic; §4.3: the Funk–Hecke
  formula (§§2.4 and 4.3).

### From TauCetiRoadmap.HermiteExpansionsInPolarCoordinates

- §2.2: the basis of the functions `L_n^{(l + d/2 − 1)}(|v|²/2)Y(v)`; §3.2: their Fourier transform
  with the Gaussian weight (§4.3).

### From TauCetiRoadmap.LaguerreJacobi

- §1.2: Laguerre polynomials (§4.3).

### From TauCetiRoadmap.GalerkinMethodsAndLagrangeFiniteElements

- §1.1: well-posedness on closed subspaces, for §5.4.

## Beyond this roadmap

- Spectral gaps for several species.
- The response for the Coulomb weight with a rotation term, where there is no spectral gap.
- Quantum collision integrals, with `f(1 ± f)` in place of `f`.

## Prior formalization

The Lean project lean-plasma (Braams, Apache 2.0) proves the following cases, for `d = 3`, the
Coulomb weight and finitely many species, without `sorry`. Module names are relative to `Alpha/`.

- §1.1 and §1.3, for all pairs and with every species related to itself:
  `Mathematics/ForMathlib/ParallelIncrements`, `Mathematics/ForMathlib/ParallelIncrementsFamily`.
- §2.2 (dimension `|ι| + 4`) and §4.2 for the Landau form: `Plasma/Collisions/LinearizedLandau`,
  `Plasma/Collisions/WeakCollisionInvariants`.
- §3.1 and the Landau part of §3.3, for positive `C¹` densities:
  `Plasma/Collisions/EntropyProduction`, `Plasma/Collisions/MaxwellianRigidity`.
- §§5.1, 5.2, 5.4 and 5.5 in finite dimension: `Mathematics/ForMathlib/SkewResponse`,
  `Mathematics/ForMathlib/GalerkinBound`, `Mathematics/ForMathlib/MomentRelaxation`,
  `Plasma/Transport/Reciprocity`.
- §6.2 for the axis `e₃`: `Plasma/Transport/ViscosityCoefficients`.

The targets above are more general, and the statements of that project are not prescriptive.

## References

- C. Baranger and C. Mouhot, *Explicit spectral gap estimates for the linearized Boltzmann and
  Landau operators with hard potentials*, arXiv:math/0607532v1. Page numbers are those of the arXiv
  version.
- S. Chapman and T. G. Cowling, *The Mathematical Theory of Non-uniform Gases*, 3rd ed., Cambridge
  University Press, 1970 (reprint 1990).
- E. M. Lifshitz and L. P. Pitaevskii, *Physical Kinetics*, Course of Theoretical Physics 10,
  Pergamon, 1981.
- C. Mouhot, *Explicit coercivity estimates for the linearized Boltzmann and Landau operators*,
  arXiv:math/0607538v1. Page numbers are those of the arXiv version.
- C. Villani, *Fisher information in kinetic theory*, arXiv:2501.00925.
