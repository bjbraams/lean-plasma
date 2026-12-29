Add roadmap: fast phases and adiabatic invariants
This roadmap treats systems in which one angle turns fast while the other variables change slowly: how good the averaged system is, how it is improved to any order in the small parameter, and why adiabatic invariants are nearly constant.

- The averaging theorem for one fast phase whose frequency depends on the slow variables, with the error `Cε` over the time `T/ε`.
- Its form without an angle coordinate, for a fast motion along the orbits of a circle action, which may have fixed points.
- Changes of variables that remove the phase to every order, and the error `Cε^N`.
- Lagrangians that are linear in the velocities: Liouville's theorem for a one-form that may depend on the time, and the determinant for `𝐀 + u𝐛`.
- Adiabatic invariance of the action, to every order, and the harmonic oscillator with an explicit bound.
- Fast rotation of the velocity about a vector field in `ℝ³`: the invariance of `|v_⊥|²/(2|B|)`, and the limit motion along a field line. This is the motion of a charged particle in a strong magnetic field.

**Suppliers.** Mathlib and Tau Ceti at the pin only. The Tau Ceti modules `PeriodicAveraging/Mean` and `PeriodicAveraging/Primitive` implement targets of PeriodicAveragingForODEs, Layer 1, on main. No supplier is an open pull request.

**Ownership.** I searched the roadmaps on main at `8b2c01e24a2`, and the titles and descriptions of the open roadmap pull requests, and found no owner of a target. PeriodicAveragingForODEs has a given period and the first order, and excludes higher orders. SymplecticGeometry/IntegrableSystems constructs the action–angle variables in which Layer 4 is written. Nearest open pull requests: #480 (Hamiltonian systems and moment maps), #3907 (periodic orbits and the Poincaré map), #9848 (the equation `∂_w f = g` for linear flows on tori) and #9998 (period and action integrals in one dimension). None is consumed.

**Targets.**
- 12 Lean-named theorems, all with a `sorry` proof.
- 4 further bullets are targets of the same standing, stated in prose (3.1, 3.2, 4.2, 5.2).
- All owned definitions are complete.

With `lake env lean` at Lean 4.37.0-rc1, Mathlib `9a422c5` and Tau Ceti `9843f4f`, `Suggested.lean` compiles with 12 `sorry` warnings and no other warnings. `check_sections.py --strict` and `check_roadmap_topics.py` report no errors.

**Prior formalization.** [lean-plasma](https://github.com/bjbraams/lean-plasma) at `800389f` proves without `sorry` the algebra of the averages over a rotation, and no estimate of an error; the README has the details.

**Checks.** The numbers in the Checks were recomputed. These arguments are not taken from a source in the form given and deserve a reviewer's attention: 1.2 near fixed points of the action; 2.1 with a remainder in place of a formal series; 4.2 by Lie series, in particular that the correction depends on the parameter locally; and the constants of 5.1 and 5.2, uniform for `ε > 0`.

**AI assistance.** The subject and scope were set by the author for applications in plasma physics. The text and `Suggested.lean` were written with AI assistance and revised with Claude Opus 5.6 after independent AI reviews of the draft.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
