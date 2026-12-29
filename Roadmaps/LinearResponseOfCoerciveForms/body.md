Add roadmap: linear response of coercive forms
This roadmap treats the equation `A(x, y) + M(x, y) = ⟨b, y⟩` with a symmetric coercive form `A` and a skew form `M` on a Hilbert space: the relations and bounds between the coefficients `⟨a, x⟩`, and their number when the problem is symmetric under rotations.

- Onsager–Casimir reciprocity: the response operators of `A + M` and `A − M` are adjoint.
- The skew part does not raise a diagonal coefficient, and a variational principle characterizes the diagonal coefficients.
- Trial subspaces, elimination of a subspace, and the relaxation of the evolution equation to the response with an explicit error.
- Linear maps of vectors and of symmetric trace-free matrices that commute with the rotations about an axis in `ℝ³`: spaces of dimension three and five.
- Transport tensors of sources that are equivariant under rotations, with the signs, bounds and parities of their coefficients.

**Suppliers.** Mathlib and Tau Ceti at the pin only. No supplier is an open pull request.

**Consumer.** A roadmap on the linearized Boltzmann and Landau operators and their transport coefficients is submitted separately and depends on this one.

**Ownership.** I searched the roadmaps on main at `14789e26fd7`, and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. Discrete well-posedness and quasi-optimality are in GalerkinMethodsAndLagrangeFiniteElements and MixedAndNonconformingFiniteElements, and isotropic tensors in EllipticSystemsAndElasticity §4.1 and QuasilinearHyperbolicSystems §9.1. The nearest open pull request is #4670 (variational inequalities), which is not consumed.

**Targets.**
- 7 Lean-named theorems with a `sorry` proof, and 9 with their short proofs, to be moved as they stand (among them reciprocity and monotonicity).
- The further bullets of the layers are targets of the same standing, stated in prose.
- All owned definitions are complete.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `9843f4f`, `Suggested.lean` compiles with 7 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves without `sorry` some of the statements in finite dimension; the README has the details.

**Checks.** The numbers in the Checks were recomputed, and the dimensions of the spaces of maps in Layer 2 were computed numerically for `d = 2, …, 5`. As a test of the statements, the variational principle and the dependence on the form were also proved in a scratch file.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after an independent AI review of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
