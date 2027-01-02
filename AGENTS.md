# Project instructions for lean-plasma

If `AGENTS.local.md` exists, read and follow it as well. It holds instructions for
one machine and is not under version control. This file takes precedence over any
shared defaults named there.

## Standards

- All proofs are complete. Do not use `sorry`, new axioms or `native_decide`.
- Follow the Mathlib conventions for names and style, with lines of at most 100
  characters. Give every declaration a docstring that states the mathematics or physics.
- Do not use tables in Markdown files, because they do not print well. Use a list or subsections
  instead.
- Use `public import` only for modules that the statements need.
- Keep the entry point `Alpha.lean` sorted and complete.

## Build settings

- Run `lake exe cache get` once and then `lake build` from this directory. The build must
  give no errors or warnings. Its output belongs in `.lake/build-plasma`.
- Preserve the pins in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

## Dependencies

Lean and Mathlib are pinned to `v4.37.1`. Physlib is pinned to the commit `40ede53a` of its master
branch, which uses the same versions. TauCeti has no tag for that version and is pinned to
`v4.37.0`. The single
[Physlib package](https://github.com/leanprover-community/physlib) provides
both `Physlib` and `PhyslibAlpha`. Use the checkout in
`.lake/packages/Physlib` for reference. Keep local work in this project.

- For general mathematics search Mathlib, then TauCeti, then local code.
  Keep Mathlib candidates on a Mathlib-only dependency path.
- For physics search Physlib and PhyslibAlpha first. Import the specific
  modules needed, for example `Physlib.SpaceAndTime.Space.Basic`. Prefer
  core definitions where available. Build new dependency modules from
  this root with `lake build <Module>`.
- During development import TauCeti modules freely when Physlib and
  PhyslibAlpha do not already contain the material. Import specific modules.
- Before importing a TauCeti module, look for a copy at the same relative path
  under `PhyslibAlpha/Mathematics/TauCeti/` in the Physlib checkout, and search
  PhyslibAlpha for the declaration names. If there is a copy, import that one
  in `Alpha/`. A copy and its original often declare the same names, and Lean
  then refuses to import both, even indirectly ("environment already
  contains ..."). For the same reason do not import all of `PhyslibAlpha`
  together with TauCeti.
- `Alpha/Mathematics/` must not import PhyslibAlpha, so it uses the TauCeti original.
  Check for a clash when a physics module imports such a module.
- Physlib does not depend on the TauCeti package. For submission replace each
  TauCeti import as described under "Replacing TauCeti imports" below.

## Project scope

[Topics.md](Topics.md) outlines candidate results in high-temperature plasma
theory for eventual contribution to PhyslibAlpha and Physlib.
[Development.md](Development.md) records the status and the order of work. Keep
its status section up to date when targets are completed.

- Place physics in `Alpha/`, with `Alpha.lean` as its entry point. This directory mirrors
  `PhyslibAlpha/`: the module `Alpha.X.Y` is meant to become `PhyslibAlpha.X.Y`. It is not
  itself called `PhyslibAlpha` because the Physlib package already provides a library of
  that name, and Lake cannot resolve the modules of both.
- Do not keep a copy of a module of PhyslibAlpha. Import the original. If this project has
  additions to it, the module at the same path in `Alpha/` imports the original publicly and
  contains only the additions. Delete it when they are merged. The exceptions are in
  Section 8 of [Development.md](Development.md#dependencies).
- Code that extends an object or area of Physlib goes to the same area in `Alpha/`, for
  example `Alpha/ClassicalMechanics/`, under the namespace of the Physlib object. Kinetic
  theory is in `Alpha/KineticTheory/` under the namespace `KineticTheory`. Code specific to
  plasma physics goes to `Alpha/Plasma/` under the namespace `Plasma`.
- Place general mathematics in `Alpha/Mathematics/`: special functions in
  `SpecialFunctions/`, and material intended for Mathlib or TauCeti in `ForMathlib/`.
  Keep these modules independent of physics: they import Mathlib, TauCeti and each
  other only, and those of `ForMathlib/` import no other part of `Alpha/`. The physics
  modules may import them as needed.

## Preparing physics for PhyslibAlpha

Follow the current [contribution handbook](https://github.com/leanprover-community/physlib/tree/master/docs/ContributionHandbook),
especially its [PhyslibAlpha chapter](https://github.com/leanprover-community/physlib/blob/master/docs/ContributionHandbook/PhyslibAlpha.md),
and [upstream agent instructions](https://github.com/leanprover-community/physlib/blob/master/AGENTS.md).
The handbook on the target branch can be newer than the pinned checkout.

### Organization and names

- Alpha receives a brief review for useful, recognizable physics that fits
  the existing library. Prepare one coherent contribution at a time.
  Mirror the corresponding Physlib area and plan for eventual promotion
  to core. Reuse existing structures, units and typed physical constants.
- Organize a directory around a physical object. Define it and its basic
  properties in `Basic.lean`. Name further modules after a derived definition
  or a single property. Put each result with the most specific object it
  concerns. For example, `ClassicalMechanics/ChargedParticle/Basic.lean` of PhyslibAlpha defines
  `ClassicalMechanics.ChargedParticle`, with `Gyrofrequency.lean` in the same directory
  for its gyrofrequency and related lemmas.
- Normally use one namespace per file, that of the main structure. Use
  Mathlib naming and spell out physical quantities, for example
  `ClassicalMechanics.ChargedParticle.gyrofrequency`. Reserve short symbols for scoped notation.
  When porting, follow the destination object's namespace. Check for name
  collisions when Physlib, PhyslibAlpha and QuantumInfo are imported together.
- Keep entry-point imports sorted. Upstream, list every Alpha module in
  `PhyslibAlpha.lean`. Physlib and QuantumInfo must never import Alpha.

### Documentation and proofs

- Write for a physicist. Explain the model, physical meaning, assumptions,
  units, sign conventions and approximation regime. Match notation to the
  declarations. Document each public declaration so it stands on its own.
- In all modules, also those of `Alpha/Mathematics/`, use a `/-! ... -/` header with a `#` title, a one-line
  summary, then `## i. Overview`, `## ii. Key results`,
  `## iii. Table of contents` and `## iv. References` in order. List the
  numbered sections in the contents. Use `## A. ...`, `### A.1. ...` and
  `#### A.1.2. ...` for the body. Omit final periods from headings.
  See `Physlib/ClassicalMechanics/HarmonicOscillator/Basic.lean` upstream.
- Give authors, title, exact source location and `[ref: key]` in the
  references section. Reuse bibliography entries. The current upstream
  handbook places Alpha-only entries in `docs/references-physlibAlpha.bib`
  and shared entries in `docs/references.bib`. Check the target branch.
- Use `lemma` by default. Reserve `theorem` for established named results
  in physics, document them and register their fully qualified names under
  `[PhyslibAlpha]` in `scripts/lint/exemptions/Theorems.txt` when porting.
  Avoid vacuous claims, circular assumptions and redundant wrappers.
  Submit complete proofs without `sorry` or new axioms.

### Replacing TauCeti imports

- A submission to PhyslibAlpha must not import TauCeti. First check whether the
  target branch or its Mathlib now has the material, and use that if so.
- Otherwise copy the needed code, with its TauCeti prerequisites, to the same
  relative path under `PhyslibAlpha/Mathematics/TauCeti/`. Copy only what the
  contribution needs, and change the imports to match.
- Follow the existing copies there: keep the TauCeti copyright, license and
  authors header and the original declaration names, and adapt the module
  documentation to the Physlib format.
- Build the result in the destination checkout, where TauCeti is not available.

### Upstream checks

- In the destination checkout, follow the current Alpha CI instructions.
  Check `module_doc_lint`, `theorem_lint`, `runPhyslibAlphaLinters`,
  `alphaFileImports`, `noAlphaImports`, the Alpha style checks and joint
  imports. These are upstream checks, separate from the local Lake build.
- For agent-written Alpha code run the upstream `handbook-alignment` skill
  as directed by the handbook. Follow the [AI policy](https://github.com/leanprover-community/physlib/blob/master/AI-POLICY.md).
  The human author verifies the physics, proofs and references, writes
  the PR description and handles reviewer correspondence.
