# lean-plasma

A formalization of high-temperature plasma theory in [Lean 4](https://lean-lang.org/), with
magnetic confinement fusion as the central application. It builds on
[Mathlib](https://github.com/leanprover-community/mathlib4),
[TauCeti](https://github.com/TauCetiProject/TauCeti) and
[Physlib](https://github.com/leanprover-community/physlib).

## Contents

- `Alpha/` has the physics and mirrors the layout of PhyslibAlpha, with the code specific to
  plasma physics in `Alpha/Plasma/`. It covers particle motion, distribution
  functions and the Maxwellian, kinetic and fluid equations, waves and stability, Coulomb collisions and transport,
  magnetohydrodynamics, magnetic confinement, drift waves, and fusion energy and exhaust.
- `Alpha/Mathematics/` has general mathematics that does not depend on physics.
- [Topics.md](Topics.md) surveys the subject as a list of numbered targets, with an extensive
  bibliography.
- [Development.md](Development.md) gives the state of the work, the known gaps and
  restrictions, and the plans.

## Status

The targets that the survey rates as elementary or intermediate have been formalized, some of
them in part or under restrictions. Most of the harder targets are open. `Development.md` lists
the details. There is no `sorry`, and the proofs use only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`.

Lean checks the proofs. Whether a statement expresses the intended physics is for the reader to
judge, and corrections are welcome.

## Relation to Physlib

This repository is a place of development. Selected parts are meant for PhyslibAlpha and
eventually Physlib, in small contributions adapted to the library, and the general mathematics
for Mathlib or TauCeti. Definitions and names may change here as that proceeds.

Other authors have formalized related parts of plasma physics. See
[Lean formalizations](Topics.md#lean-formalizations) in the bibliography.

## Building

Lean and Mathlib are pinned to `v4.37.1`, Physlib to a commit of its master branch for the same
versions, and TauCeti to `v4.37.0`.

```bash
git clone https://github.com/bjbraams/lean-plasma.git
cd lean-plasma
lake exe cache get
lake build
```

## Use of AI

The Lean code and the documents were written largely by AI agents (Claude, by Anthropic) under
the direction of the author.

## License

Copyright (c) 2026 Bastiaan J. Braams. Released under the Apache License 2.0, see
[LICENSE](LICENSE).
