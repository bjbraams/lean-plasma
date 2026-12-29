# Notes on the draft

Working notes, not part of the submission.

- Written on 29 December 2026, to cover `VolterraDecay`, `VolterraResidues` and the use of
  `HalfLineFourier` in `Alpha/Mathematics/ForMathlib/`. It is the only roadmap planned for the modules
  that the earlier filings left out.
- §3.2 has no decay hypothesis on the transform of the kernel, unlike `VolterraResidues`: the
  continuation lemma of §2.2 takes the place of the shift of the contour.
- Counting the exponents (Nyquist) is left out: HalfPlaneZerosAndCauchyIntegrals counts zeros in a
  half-plane. It is an open pull request, and is not named in the README.
- Locators read in the text: Gripenberg–Londen–Staffans, Chapters 2, 3 and 7; Prüss §0.4;
  Mouhot–Villani (arXiv), Lemma 3.6. Also consulted: Diekmann–van Gils–Verduyn Lunel–Walther,
  Chapter I; Brunner (2017), Chapter 6.
- Independent review of 29 December 2026: 16 findings, all applied. No false Lean statement. Stated since
  then: small kernels on the line (§2.1) and poles of any order (§3.3).
