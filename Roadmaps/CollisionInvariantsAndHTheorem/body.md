Add roadmap: collision invariants and the H-theorem
This roadmap determines the measurable solutions of the functional equation of the elastic collision, `ψ_i(v′) + ψ_j(w′) = ψ_i(v) + ψ_j(w)`, for several species with masses `m_i` in every dimension `d ≥ 2`, and draws the consequences for the Boltzmann and Landau operators:

- maps `g` with `g(v) − g(w)` parallel to `v − w`, for all pairs, for almost all pairs, and for families in which only a connected set of pairs is compared;
- the collision invariants of several species: smooth, with weak gradients, and measurable, also when the relation is known only on a set of angles of positive measure;
- integrable densities with `f_i(v′)f_j(w′) = f_i(v)f_j(w)`, or with parallel Landau drift, are Maxwellians with a common temperature and mean velocity;
- the H-theorem for general Boltzmann kernels and Landau weights, with its equality case; the Boltzmann case needs no regularity, moments or positivity of the densities;
- the quadratic forms of the linearized operators, their finite-energy space and their kernel, of dimension `d + 1` plus the number of species.

**Suppliers on main.**
- HardSphereDynamicsAndKineticLimits §§2.1, 2.2 (the collision map for equal masses, used in 2.1) and §9.7 (Maxwellians and their moments, used in 2.5, 3.4, 4.1). It leaves the converse for collision invariants to another roadmap; 2.4 here is that converse.
- FluidMechanicsAndKineticTheoryDictionary §§6.1, 6.2, 6.4 and 6.8: the operators for one species, used in 2.1, 3.1, 3.2, 3.4 and 4.1.
- SpecialFunctionsHigherSpheres §§2.2, 3.1, 4.1 and 4.3: harmonics and the Funk–Hecke formula, used in 2.4.

No supplier is an open pull request.

**Ownership.** I searched the roadmaps on main at `ece7efb6978`, and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. The Scope section states the boundaries, among them those with KineticHypocoercivity and DifferentialEntropyAndEntropyPower §1.3. Spectral gaps and transport coefficients of the linearized operators are left out.

**Targets.**
- 14 Lean-named theorems: 13 with a `sorry` proof, and 1 proved (`postCollision_eq_scatter`).
- The other bullets of the layers are targets of the same standing, stated in prose.
- All owned definitions in `Suggested.lean` are complete.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `f98bd9c`, `Suggested.lean` compiles with 13 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors. `Suggested.lean` has a copy of `landauKernel` of FluidMechanicsAndKineticTheoryDictionary, since a roadmap does not import another.

**Related Tau Ceti work after the pin.** `TauCeti.HardSphere.maxwellian`, `maxwellian_apply` and `maxwellian_scatter_mul`: the Maxwellian for hard spheres, and the invariance of the product under the collision map for equal masses.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves without `sorry` the cases `d = 3` with the Coulomb weight and finitely many species, each related to itself; the README lists them with their hypotheses.

**Checks.** The numbers in the Checks were recomputed. Several proof routes are not taken from a source and deserve a reviewer's attention: two maps in dimension two (1.3), sets of angles and the general measurable case (2.4), and completeness of the finite-energy space for the Landau form (4.1).

**AI assistance.** The subject and scope were set by the author for applications in plasma kinetic theory. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after independent AI reviews of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
