# Notes on the draft

Working notes, not part of the submission. Draft of 28 December 2026. Unlike the other directories
here, this one is an amendment: README.md, Suggested.lean and metadata.toml are the files of the
merged roadmap (pull request 5880, upstream/main `974480aa8`) with additions.

## Where task B4 belongs

- *Screened kernel.* Owned: RelativisticQuantumFieldTheory §7.1 has the kernel of `(m² − Δ)⁻¹` in
  every dimension, its heat integral, transform and exterior decay, and §7.3 the limit `m → 0`.
  CapacityAndFinePotentialTheory §8.2 has the same kernel as a Bessel kernel, with the closed form on
  `ℝ³` as a Check. Nothing is proposed.
- *Hessian of `|x|`.* In Tau Ceti at the pin `f98bd9c`, for every power that is locally integrable
  (`Analysis/Sobolev/WeakDeriv/NormRpow.lean`). What was missing is the next degree, `−n`, where a
  point mass appears: §§2.5 to 2.7.
- *Rapidly decaying data.* For Schwartz data, §1.3 of this roadmap and Tau Ceti's regularization
  theorem. For data of finite decay, §2.4.
- *Paired singular integrals.* §2.4, with polynomial and logarithmic factors.

This roadmap named the degree `−n` under "Beyond this roadmap", so the amendment carries out what it
announced. That bullet now names the degrees `−n − k`.

## What is changed

- Added: §§2.4 to 2.8, at the end of Layer 2, so that no section is renumbered. No text of an
  existing section is changed.
- Edited: Summary, "How to read the build", consumers, ownership, suppliers, "Beyond this roadmap",
  prior formalization, references; in Suggested.lean the header, two `open scoped` names, the new
  declarations before Layer 3 and eight `#check`s.

## Ownership check

- Read: RelativisticQuantumFieldTheory §§6.7, 7.1, 7.3; NewtonianPotentialAndKelvinTransform Layer 4
  and its ownership section; TimeHarmonicScattering §1.1; CapacityAndFinePotentialTheory §8.2;
  PDE §2.3; RealVariableHarmonicAnalysis §9.4; FluidMechanicsAndKineticTheoryDictionary §§6.4, 6.8.
- RelativisticQuantumFieldTheory §6.7 is the nearest: homogeneous extension on compactly supported
  tests, abstractly. §2.6 is an explicit tempered distribution. A reviewer may ask about this.
- Implementation of the merged roadmap is under way in Tau Ceti: 61342, 61482, 64444, 64613, 66897
  and 68167 are merged; 62530 (§§1.1, 1.2, 2.2), 70336 (§4.3) and 70970 (§2.3) are open. By their
  titles, and the descriptions of 62530 and 70970, none touches §§2.4 to 2.8.

## Choices

- `sphericalFinitePart` is defined as a divergence, for every integrable `Ω`, so that the definition
  is complete in Lean without a convergence proof. For `n = 1`, `Ω = sgn` it is the definition of
  `principalValueInv`.
- §2.8 is stated for every integrable `Ω`; Grafakos has integral `0`. The constant is
  `γ + log 2π`.
- §2.7 is stated for every function of degree `1 − n`, not only for the Newtonian kernel.

## Numerical checks

All numbers in the Checks of §§2.4 to 2.8 were computed by quadrature on both sides.

## Doubts for the independent reader

- Own arguments: §2.4; §2.5; §2.6; §2.7, that the mean is zero because the truncated integral
  converges; §2.8, the constant for `Ω` of nonzero integral, and `c = 0` from radial test functions.
- Dimension `0`: every statement was read there; both sides are `0`, or `n ≥ 1` is assumed.
- The copy of Hörmander that was read is the 1983 edition.
- The section on prior formalization cites lean-plasma, which must be pushed before submission.

## Independent review, December 2026

An independent reader reviewed the draft, and the README and `Suggested.lean` were corrected. Names,
section numbers and open points above that differ from the README are those before the review. §2.4
has bounds for the factors and a negative control, and the Lean statements are for `𝕜`-valued
distributions.

Remaining: This is an amendment of a merged roadmap, not a separate submission.
