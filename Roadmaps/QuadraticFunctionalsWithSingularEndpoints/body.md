Add roadmap: quadratic functionals with singular endpoints
This roadmap decides when the functional `∫ (f u'² + g u²) dx` is nonnegative on functions that vanish near the ends of an interval, for coefficients that may be singular at the ends.

- Layer 1: Jacobi's criterion and positive solutions, for coefficients that are continuous inside the interval.
- Layer 2: an endpoint where `f` and `g` behave like `A x^α` and `−C x^{α−2}`: the threshold `4C = (α − 1)²A`, the critical case, and the small and large solutions.
- Layer 3: the criterion for the whole interval, by the zeros of a principal solution, and singular points inside the interval.
- Layer 4: a simple pole of the potential in `y'' = qy`: the logarithm in the derivative, the jump of the derivative of the outer solution, its relation to the minimum of the energy, and its dependence on a parameter.

In plasma physics these are the criteria of Suydam and Newcomb and the theory of tearing modes.

**Suppliers.** Mathlib and Tau Ceti at the pin only: linear differential equations with integrable coefficients, and Hardy's inequalities. No supplier is an open pull request.

**Ownership.** I searched the roadmaps on main at `35371276c7f`, and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. The nearest roadmaps on main are RegularSturmLiouvilleProblems (merged as #3530), which treats the same equation with coefficients that are regular at both ends, and leaves out the quadratic form and singular ends; OperatorTheory/UnboundedOperators §§4.7, 4.8 and 4.10 (self-adjoint operators); and HardyHilbertAndCarlemanInequalities §§2.2 and 2.3. None is consumed.

**Targets.**
- 25 Lean-named theorems with a `sorry` proof. One further lemma, which identifies the two forms of the equation, is proved.
- 4 further bullets are targets of the same standing, stated in prose.
- All owned definitions are complete.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `9843f4f`, `Suggested.lean` compiles with 25 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves special cases without `sorry`; the README lists them.

**Checks.** The numbers in the Checks were recomputed, and the criteria were compared with finite-element computations for several values of `α` in an independent review. These arguments are not taken from a source and deserve a reviewer's attention: 2.2 for a general rate `x^σ`; 2.3 under limits of the coefficients only; 3.2 for principal solutions in general; 3.3; and 4.2–4.4 for a nonzero residue `c`.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after independent AI reviews of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
