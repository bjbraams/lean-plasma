Add roadmap: Volterra convolution equations
This roadmap treats the equation `x(t) = f(t) + ∫₀ᵗ k(t − s) x(s) ds` on the half-line, with a locally integrable kernel in a Banach algebra, and the behaviour of its solutions for large `t`.

- The resolvent of a kernel, and the solution formula.
- The Paley–Wiener criterion: the resolvent of an integrable kernel is integrable if and only if `1 − k̂(z)` is invertible for `Re z ≥ 0`, with the version for an exponential weight.
- Stability: bounds and limits of the solution, and in finite dimension the characterization of the integrable resolvents by the decay of the solutions.
- Characteristic exponents: the expansion of the resolvent and of the solution in exponentials with polynomial coefficients, with a remainder; the dominant real exponent of a nonnegative kernel.
- Integrodifferential equations `x′ = ax + k ∗ x + f`.

**Suppliers.** Mathlib and Tau Ceti at the pin only. No supplier is an open pull request.

**Consumers.** The linearized Vlasov–Poisson equation and Landau damping, equations with age structure, and equations with memory. No submitted roadmap depends on this one.

**Ownership.** I searched the roadmaps on main at `68e1d65427c`, and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. The nearest roadmaps on main are SecondKindIntegralEquations (Volterra equations on a bounded interval), MarkovChainsAndRenewal §6.2 (the renewal equation of a probability measure), StablePopulationTheory (discrete time) and LaplaceTransformConditionalConvergenceAndAbscissae §4.3 (inversion by residues); the README states the boundaries. The nearest open pull request is #9847, which counts zeros in a half-plane; that is left out here.

**Targets.**
- 27 Lean-named theorems, all with a `sorry` proof.
- The further bullets of the layers are targets of the same standing, stated in prose.
- The three owned definitions are complete.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `9843f4f`, `Suggested.lean` compiles with 27 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves without `sorry` the bound for small kernels, and the expansion at simple zeros under a decay hypothesis on the transform; the README has the details.

**Checks.** The explicit solutions and resolvents in the Checks were recomputed.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance (Claude Opus 5.6) and revised after an independent AI review of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
