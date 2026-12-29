Add roadmap: transport theorems for moving domains and level sets
This roadmap gives the derivatives of integrals whose domain moves.

- Layer 1: the Piola transform, also for singular derivatives, and balance laws in moving coordinates.
- Layer 2: the determinant along a `C¹` motion, and Reynolds' transport theorem for a compact set that is carried by a `C¹` flow, without conditions on its boundary.
- Layer 3: integrals of forms over moving cubes and tori with data of class `C¹`; the flux through a moving closed hypersurface, the circulation along a moving loop, and fields that are transported by a flow.
- Layer 4: regular level sets in a Euclidean space, without coordinates: continuity in the level and the time, the derivatives of volumes and fluxes, and balance laws between moving level sets.
- Layer 5: families of tori with periodic coordinates and their averaged balance laws, with sources.

**Suppliers.** Mathlib and Tau Ceti at the pin only: Piola's identity, Jacobi's formula, the area formula for graphs, the coarea formula and the divergence theorem for compact support. No supplier is an open pull request.

**Ownership.** I searched the roadmaps on main at `35371276c7f`, and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. The nearest roadmaps on main are GeometricMeasureTheory (coarea formula), FlowMatching (Liouville's formula and the continuity equation), DifferentialGeometry (Lie derivative and Stokes' theorem) and IncompressibleFluids §6.1 (the theorems of Kelvin and Cauchy for Euler flows, which Tau Ceti has). None is consumed.

**Targets.**
- 22 Lean-named theorems with a `sorry` proof. Two further theorems are proved: the form of Tau Ceti's Piola identity that 1.1 uses, and `det_jacobian_pos` in 2.1, which follows from the target before it.
- 6 further bullets are targets of the same standing, stated in prose.
- All owned definitions are complete.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `9843f4f`, `Suggested.lean` compiles with 22 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**For information.** Tau Ceti after the pin has a cofactor form of Piola's identity for maps (`Analysis/Calculus/FDeriv/Cofactor`). After a pin update it can replace the lemma for 1.1 that is proved in `Suggested.lean`.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves cases in dimension three without `sorry`; the README lists them.

**Checks.** The Checks were recomputed, and the formulas of 3.1, 4.1–4.3 and 5.2 were compared numerically on examples in an independent review. These arguments are not taken from a source in the form given and deserve a reviewer's attention: 2.1 where the determinant vanishes; 3.1 for motions and forms of class `C¹`; 4.1–4.3 for a function `Φ` that is only of class `C¹`; and 5.2 with a source.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after independent AI reviews of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
