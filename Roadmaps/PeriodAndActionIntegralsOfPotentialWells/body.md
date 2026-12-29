Add roadmap: period and action integrals of potential wells
This roadmap treats the period `T(E) = √2 ∫ dx/√(E − U)` and the action of the motion in a potential well in one dimension, as functions of the energy, and the inverse problem.

- Integrals over sublevel sets of a function on a measure space: composition, semicontinuity, and the theorem that they determine the measures of the sublevel sets.
- Regular energies: the period is of class `C^n` for a potential of class `C^(n+1)`, also in parameters; the derivatives of the action; the period as the least period of the motion.
- Critical energies: the analytic behaviour at a nondegenerate minimum with the first correction; the logarithm with its constant at a nondegenerate maximum, from both sides; power laws at degenerate extrema.
- The inverse problem without differentiability: the width of the well from its periods, wells with the same periods, isochronous wells, and existence of a well with prescribed periods.
- Integrals over balls of functions of `|v|²`, and their inversion.

**Suppliers.** Mathlib and Tau Ceti at the pin, and FractionalIntegralsAndAbelIntegralEquations §§1.1, 1.2, 2.1 and 3.1 on main, used in Layer 5 only. No supplier is an open pull request.

**Ownership.** I searched the roadmaps on main at `35371276c7f`, and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. The nearest roadmaps on main are SymplecticGeometry/IntegrableSystems (central fields), EllipticIntegrals (the pendulum), TurningPointsAndUniformAiryExpansions and the supplier above. Nearest open pull requests: #3402 (Bertrand's theorem), which has the limit of the apsidal angle for nearly circular orbits, #3339 (the Euler top) and #3907 (periodic orbits of flows). None is consumed.

**Targets.**
- 22 Lean-named theorems with a `sorry` proof, and three interface lemmas that are proved.
- The bullets without a Lean name are targets of the same standing.
- All owned definitions are complete.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `9843f4f`, `Suggested.lean` compiles with 22 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves special cases without `sorry`; the README lists them.

**Checks.** The numbers in the Checks were recomputed. These arguments are not taken from a source and deserve a reviewer's attention: 2.2 for class `C^n`; 3.1, the first correction for class `C⁴`; 3.2, the constant term for class `C³` on both sides; 3.3; and 4.4, where the period is prescribed at every energy, and the precise condition.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after independent AI reviews of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
