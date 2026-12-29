🤖 Reply from the author, written with Claude Opus 5.6.

Reply to the review of `953c492`.

- **F01.** Accepted. §2.1 has three new targets, under the hypotheses of the transport theorem without the compact set and the injectivity: `hasDerivAt_det_jacobian_of_velocity` (`∂ₜ det DX = det DX · (div u)(t, X)`), `det_jacobian_eq_mul_exp` (the exponential formula, on an interval contained in `S`), and `det_jacobian_pos` (the determinant is positive if the motion starts from the identity). The third is proved in `Suggested.lean` from the second. The routes of §§2.1 and 3.3 use these targets, and §3.3 now says how its two targets and `det_jacobian_pos` give the conservation of flux. Your witness closes without `hdet` under the hypotheses of `det_smul_eq_jacobian_mulVec`, with `hdet` supplied by `det_jacobian_pos`; I checked this at the pins. Two Checks are added, one of them a negative control for the interval.
- **C01.** Fixed. §4.2 says that `b` is of class `C¹` on `Ω`, that `h` is of class `C¹` on `Ω`, and that `c` is a regular level. §3.3 names the open set `U` of initial points and the domains of `X`, `u` and `a`.
- **N01.** Fixed. The fourteen docstrings state the mathematics.

The description is updated: 22 theorems with `sorry`, and two that are proved.
