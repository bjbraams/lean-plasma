Add roadmap: the Vlasov–Poisson system and mean-field limits
This roadmap treats the equation for the density on phase space of many particles that interact through pair forces of strength `1/N`, its derivation from the particles, and the case of Coulomb and gravitational forces in `ℝ³`.

- The mean-field equation of a Lipschitz kernel: existence and uniqueness of the flow and of solutions as curves of measures, Dobrushin's estimate in `W₁`, the mean-field limit, and propagation of chaos.
- The Vlasov equation on phase space: preservation of volume, classical solutions, conservation of momentum, energy and angular momentum, and stationary solutions.
- The Coulomb field of a bounded density, and stability and uniqueness for the Vlasov–Poisson system with bounded densities.
- Global classical solutions of the Vlasov–Poisson system for `C¹` data with compact support, for both signs of the force (Pfaffelmoser, Schaeffer).
- The approximation of these solutions by particles with a softened force.

**Suppliers.** Mathlib and Tau Ceti at the pin, FlowMatching §1.4, and CoulombAndRieszGases §2.2. No supplier is an open pull request.

**Consumers.** Stability of equilibria by energy and Casimir functionals, Landau damping, and physics libraries. No submitted roadmap depends on this one.

**Ownership.** I searched the roadmaps on main and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. On main the Vlasov equation is mentioned only in OptimalTransport. The nearest roadmaps are OptimalTransport, FlowMatching, CoulombAndRieszGases, HardSphereDynamicsAndKineticLimits and IncompressibleFluids; the README states the boundaries.

**Targets.**
- 71 Lean-named theorems. Three short ones are proved, and the other 68 have a `sorry` proof.
- The further statements of the layers are targets of the same standing, stated in prose.
- The definitions are complete.

With `lean` at Lean 4.38.0-rc2, Mathlib `3b556f8` and Tau Ceti `cfcbe3f`, `Suggested.lean` compiles with 68 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**Prior formalization.** J. K. Miller's Vlasov_Meanfield_Formalization (arXiv:2607.08986) proves without `sorry` the well-posedness, Dobrushin's estimate and the mean-field limit for a Lipschitz gradient force on Euclidean space, which overlaps with Layer 1 and §2.1. J. Bedrossian's LandauDamping-Public (arXiv:2609.16801) proves nonlinear Landau damping on the torus, which is out of scope here. [lean-plasma](https://github.com/bjbraams/lean-plasma) has the volume-preserving flow, the Newtonian potential, and the conservation of energy for given classical solutions of the periodic system. The README has the details.

**Checks.** The constants and explicit solutions in the Checks were recomputed.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance (Claude Opus 5.6) and revised after an independent AI review of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
