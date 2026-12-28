Add roadmap: linear flows on tori and small divisors
This roadmap treats the equation `∂_w f = g` on the torus `ℝᵈ/ℤᵈ`: when `g` is the derivative of a function `f` along the linear flow of a constant vector `w`, and how regular `f` is.

- Invariant functions and uniform time averages for every `w`, resonant ones included.
- Criteria without arithmetic: the theorem of Gottschalk and Hedlund for homeomorphisms and flows on compact Hausdorff spaces; periodic flows, with an explicit solution as a weighted integral over a period; square integrable solutions.
- Diophantine vectors: the lower bound for the exponent, almost all vectors, generic vectors, and vectors with independent coordinates in a number field.
- Solutions for Diophantine `w`, with estimates for `C^K`, smooth and analytic data, and the converse: if every smooth `g` with mean zero has a smooth solution, `w` is Diophantine.
- For the other nonresonant `w`, a smooth `g` with mean zero whose integrals are unbounded along every orbit.
- Translations of the torus, and flows with variable speed.
- Families `w(x)` that cross resonances transversally, with a solution smooth in all variables, and a counterexample at a critical point.

**Suppliers.** Mathlib and Tau Ceti at the pin only. Two of the Tau Ceti modules implement targets of roadmaps on main: PeriodicAveragingForODEs, Layer 1 (the periodic primitive, used in 2.2), and DiophantineApproximationAndTranscendence §0.5 (the exponent of a linear form, used in 3.1). No supplier is an open pull request.

**Ownership.** I searched the roadmaps on main at `ece7efb6978`, and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. Neighbours on main are ClassicalErgodicTheory (ergodic properties of flows, and coboundaries in §8.5), PeriodicAveragingForODEs, ProbabilisticAndMetricNumberTheory, RotationDiscrepancy and NoncommutativeGeometry. Nearest open pull requests: #3338 (circle homeomorphisms and Denjoy's theorem), which leaves out small divisors, and #6254 (suspension flows). Neither is consumed.

**Targets.**
- 27 Lean-named theorems, all with a `sorry` proof.
- 9 further bullets are targets of the same standing, stated in prose.
- All owned definitions are complete, and no definition is copied from the library.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `f98bd9c`, `Suggested.lean` compiles with 27 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves without `sorry` cases with `d = 2` and `w = (ι, 1)`; the README lists them.

**Checks.** The numbers in the Checks were recomputed. Several statements are not taken from a source in the form given, and their proof routes deserve a reviewer's attention: 1.2 for resonant `w`; 2.1 for flows on compact Hausdorff spaces; the exponent `τ + d/2` in 4.1 and 4.2; 5.1 for every orbit; and the transversal families of 7.1, in particular the zero of a small divisor near the end of the interval.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after two independent AI reviews of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
