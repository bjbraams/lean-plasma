Add roadmap: linearized collision operators and linear transport
This roadmap proves coercivity of the Boltzmann and Landau collision operators linearized at a Gaussian density, for general kernels and `d ≥ 2`, and determines the transport coefficients that follow from it.

- Diagonalization for Maxwell molecules, with sharp spectral gaps.
- Spectral gaps for hard potentials; weighted inequalities for soft potentials and the Coulomb interaction, and the absence of a gap for the latter.
- A comparison of the quadratic forms of the two operators, with a constant that is sharp in its dependence on the dimension.
- The self-adjoint operators on the space of finite energy, and their harmonic components.
- The three heat conductivities and five viscosities of a gas with a rotation term (a magnetic field), in closed form for Maxwell molecules.

<!-- depends-on -->
**Depends on** (suppliers still open; they merge first):
- [ ] #9844 HermiteExpansionsInPolarCoordinates
- [ ] #9846 CollisionInvariantsAndHTheorem
- [ ] #NNNN LinearResponseOfCoerciveForms
<!-- /depends-on -->

The `sections` check reports the references to these three roadmaps as unresolved until they are on main. On a copy of main with the three added it reports no errors.

**Other suppliers.** On main: FluidMechanicsAndKineticTheoryDictionary §§6.1, 6.3 and 6.4; SpecialFunctionsHigherSpheres §§2.2, 3.1, 3.3, 4.1 and 4.3; LaguerreJacobi §1.1.

**Ownership.** I searched the roadmaps on main at `14789e26fd7`, and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. FluidMechanicsAndKineticTheoryDictionary §6.5 defines the linearized Boltzmann operator and states no coercivity; KineticHypocoercivity takes a microscopic spectral gap as a hypothesis.

**Targets.**
- 9 Lean-named theorems, all with a `sorry` proof.
- The further bullets are targets of the same standing, stated in prose; the definitions in `Suggested.lean` other than `IsOrthogonalPerturbation` are copies of those of #9846.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `9843f4f`, `Suggested.lean` compiles with 9 `sorry` warnings and no other warnings.

**Checks.** The numbers in the Checks were recomputed. These arguments are not taken from a source in the form given and deserve a reviewer's attention: 1.3, the comparison of the two forms; 1.4, the extension of the weighted inequalities to all functions with values in `[0, ∞]`, the form core and the absence of a gap; 1.5, the harmonic components.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after independent AI reviews of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
