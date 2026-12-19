/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The external kink mode

The stability of a plasma column that is surrounded by a vacuum and a wall.

## i. Overview

A cylindrical plasma column of radius `a` with the axial field `B₀` and the axial period `2 π R₀` is
surrounded by a vacuum up to a conducting wall of radius `b > a`. The safety factor is `q(r)` and
`x(r) = 1 / q(r)`. A long-wavelength perturbation with the mode numbers `m = n = 1` has the radial
displacement `ξ(r)`. It changes the helical flux by `r f ξ` with `f = 1 - x`, in units of
`B₀ / R₀`. In reduced magnetohydrodynamics the change of the potential energy is, up to a positive
factor, the sum of three parts:

* the plasma part `∫₀ᵃ (r ((r f ξ)')² + r f² ξ² - r² f j' ξ²) dr`, where `j = 2 x + r x'` is the
  normalized current density;
* the edge part `a² f j ξ²` at `r = a`, from the drop of the current density to zero at the edge of
  the plasma;
* the vacuum part `∫ₐᵇ (r φ'² + φ² / r) dr`, where the helical flux `φ` equals `r f ξ` at the edge
  of the plasma and vanishes on the wall.

The least vacuum energy is `λ (a f ξ)²` with `λ = (b² + a²) / (b² - a²)`. The total is

`∫₀ᵃ r³ f² ξ'² dr + a² ξ(a)² (2 b² / (b² - a²)) f (1 - a² x / b²)`.

Every current profile gives the same boundary term. The minimum is attained by a rigid displacement,
and the column is unstable if and only if `a² / b² < q(a) < 1`. Without a wall this is the
Kruskal–Shafranov criterion `q(a) < 1`. A wall close to the plasma stabilizes the mode for
`q(a) ≤ a² / b²`.

## ii. Key results

- `Plasma.vacuumEnergy_ge` : The least energy of the vacuum field.
- `Plasma.kinkEnergy_eq` : The energy as a square and a boundary term.
- `Plasma.exists_kinkEnergy_neg_iff` : The stability criterion.

## iii. Table of contents

- A. The vacuum field
- B. The energy of the displacement
- C. The stability criterion

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* J. Wesson, Tokamaks. [ref: wesson_2011]
-/

@[expose] public section

namespace Plasma

open MeasureTheory intervalIntegral

/-!

## A. The vacuum field

-/

/-- The energy `∫ₐᵇ (r φ'² + φ² / r) dr` of a helical flux `φ(r) cos (θ - ζ)` in the vacuum between
the radii `a` and `b`. -/
noncomputable def vacuumEnergy (a b : ℝ) (φ φ' : ℝ → ℝ) : ℝ :=
  ∫ r in a..b, (r * φ' r ^ 2 + φ r ^ 2 / r)

/-- The factor `(b² + a²) / (b² - a²)` in the least energy of the vacuum field. -/
noncomputable def wallFactor (a b : ℝ) : ℝ := (b ^ 2 + a ^ 2) / (b ^ 2 - a ^ 2)

/-- The helical flux `c (b² / r - r)` of a vacuum field that vanishes on the wall. -/
noncomputable def vacuumFlux (b c r : ℝ) : ℝ := c * (b ^ 2 / r - r)

variable {a b : ℝ}

/-- The derivative of the flux of the vacuum field. -/
lemma hasDerivAt_vacuumFlux (b c : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (vacuumFlux b c) (-(c * (b ^ 2 / r ^ 2 + 1))) r := by
  have h := ((((hasDerivAt_inv hr).const_mul (b ^ 2)).fun_sub (hasDerivAt_id r)).const_mul c)
  simp only [← div_eq_mul_inv, id_eq] at h
  refine h.congr_deriv ?_
  field_simp
  ring

/-- The derivative by which the energy density of a helical flux `φ` differs from that of the vacuum
field with the flux `c (b² / r - r)`, up to a square. -/
private lemma hasDerivAt_vacuumBoundaryTerm (b c : ℝ) {φ : ℝ → ℝ} {φ' r : ℝ} (hr : r ≠ 0)
    (hφ : HasDerivAt φ φ' r) : HasDerivAt
      (fun r => -(c * (b ^ 2 / r + r)) * (2 * φ r - c * (b ^ 2 / r - r)))
      ((-(2 * c * (b ^ 2 / r ^ 2 + 1) * r)) * φ' + (2 * c * (b ^ 2 / r - r) / r) * φ r -
        c ^ 2 * (b ^ 2 / r ^ 2 + 1) ^ 2 * r - (c * (b ^ 2 / r - r)) ^ 2 / r) r := by
  have h1 : HasDerivAt (fun r => b ^ 2 / r) (-(b ^ 2 / r ^ 2)) r := by
    have h := (hasDerivAt_inv hr).const_mul (b ^ 2)
    simp only [← div_eq_mul_inv] at h
    refine h.congr_deriv ?_
    field_simp
  refine ((((h1.fun_add (hasDerivAt_id r)).const_mul c).fun_neg).fun_mul
    ((hφ.const_mul 2).fun_sub ((h1.fun_sub (hasDerivAt_id r)).const_mul c))).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- The energy of every helical flux that vanishes on the wall is at least `λ φ(a)²`. -/
lemma vacuumEnergy_ge (ha : 0 < a) (hab : a < b) {φ φ' : ℝ → ℝ}
    (hφ : ∀ r ∈ Set.Icc a b, HasDerivAt φ (φ' r) r) (hφ' : ContinuousOn φ' (Set.Icc a b))
    (hb : φ b = 0) : wallFactor a b * φ a ^ 2 ≤ vacuumEnergy a b φ φ' := by
  have hba : 0 < b ^ 2 - a ^ 2 := by nlinarith
  set c := φ a * a / (b ^ 2 - a ^ 2) with hc
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have hr0 {r : ℝ} (hr : r ∈ Set.Icc a b) : 0 < r := ha.trans_le hr.1
  have hφc : ContinuousOn φ (Set.Icc a b) := fun r hr => (hφ r hr).continuousAt.continuousWithinAt
  -- The energy differs from the energy of the vacuum field by an exact derivative and a square.
  set g' : ℝ → ℝ := fun r => (-(2 * c * (b ^ 2 / r ^ 2 + 1) * r)) * φ' r +
    (2 * c * (b ^ 2 / r - r) / r) * φ r - c ^ 2 * (b ^ 2 / r ^ 2 + 1) ^ 2 * r -
      (c * (b ^ 2 / r - r)) ^ 2 / r with hg'
  have hder : ∀ r ∈ Set.uIcc a b, HasDerivAt
      (fun r => -(c * (b ^ 2 / r + r)) * (2 * φ r - c * (b ^ 2 / r - r))) (g' r) r := by
    intro r hr
    rw [hu] at hr
    exact hasDerivAt_vacuumBoundaryTerm b c (hr0 hr).ne' (hφ r hr)
  have hg'c : ContinuousOn g' (Set.uIcc a b) := by
    rw [hu]
    have h0 : ∀ r ∈ Set.Icc a b, r ≠ 0 := fun r hr => (hr0 hr).ne'
    have h1 : ∀ r ∈ Set.Icc a b, r ^ 2 ≠ 0 := fun r hr => pow_ne_zero 2 (h0 r hr)
    fun_prop (disch := assumption)
  have hint := integral_eq_sub_of_hasDerivAt hder hg'c.intervalIntegrable
  have hle : ∫ r in a..b, g' r ≤ vacuumEnergy a b φ φ' := by
    refine integral_mono_on hab.le hg'c.intervalIntegrable ?_ fun r hr => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [hu]
      have h0 : ∀ r ∈ Set.Icc a b, r ≠ 0 := fun r hr => (hr0 hr).ne'
      fun_prop (disch := assumption)
    · have hrp := hr0 hr
      have h1 : 0 ≤ r * (φ' r + c * (b ^ 2 / r ^ 2 + 1)) ^ 2 +
          (φ r - c * (b ^ 2 / r - r)) ^ 2 / r :=
        by positivity
      have h2 : r * φ' r ^ 2 + φ r ^ 2 / r - g' r =
          r * (φ' r + c * (b ^ 2 / r ^ 2 + 1)) ^ 2 +
          (φ r - c * (b ^ 2 / r - r)) ^ 2 / r := by
        simp only [hg']
        field_simp
        ring
      linarith
  refine le_trans (le_of_eq ?_) hle
  rw [hint, hb, wallFactor, hc]
  have ha' := ha.ne'
  have hb' := (ha.trans hab).ne'
  have hba' := hba.ne'
  field_simp
  ring

/-- The vacuum field with the flux `c (b² / r - r)` has the least energy `λ φ(a)²`. -/
lemma vacuumEnergy_vacuumFlux (ha : 0 < a) (hab : a < b) (c : ℝ) :
    vacuumEnergy a b (vacuumFlux b c) (fun r => -(c * (b ^ 2 / r ^ 2 + 1))) =
      wallFactor a b * vacuumFlux b c a ^ 2 := by
  have hba : b ^ 2 - a ^ 2 ≠ 0 := by nlinarith
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have hder : ∀ r ∈ Set.uIcc a b, HasDerivAt (fun r => c ^ 2 * (r ^ 2 - b ^ 4 / r ^ 2))
      (r * (-(c * (b ^ 2 / r ^ 2 + 1))) ^ 2 + vacuumFlux b c r ^ 2 / r) r := by
    intro r hr
    rw [hu] at hr
    have hr' : r ≠ 0 := (ha.trans_le hr.1).ne'
    have h1 : HasDerivAt (fun r => b ^ 4 / r ^ 2) (-(2 * b ^ 4 / r ^ 3)) r := by
      have h := ((hasDerivAt_pow 2 r).fun_inv (pow_ne_zero 2 hr')).const_mul (b ^ 4)
      simp only [← div_eq_mul_inv] at h
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    refine (((hasDerivAt_pow 2 r).fun_sub h1).const_mul (c ^ 2)).congr_deriv ?_
    simp only [vacuumFlux, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  have hcont : ContinuousOn (fun r => r * (-(c * (b ^ 2 / r ^ 2 + 1))) ^ 2 +
      vacuumFlux b c r ^ 2 / r) (Set.uIcc a b) := by
    rw [hu]
    have h0 : ∀ r ∈ Set.Icc a b, r ≠ 0 := fun r hr => (ha.trans_le hr.1).ne'
    have h1 : ∀ r ∈ Set.Icc a b, r ^ 2 ≠ 0 := fun r hr => pow_ne_zero 2 (h0 r hr)
    unfold vacuumFlux
    fun_prop (disch := assumption)
  rw [vacuumEnergy, integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable, wallFactor,
    vacuumFlux]
  have ha' := ha.ne'
  have hb' := (ha.trans hab).ne'
  field_simp
  ring

/-!

## B. The energy of the displacement

-/

/-- The normalized current density `2 x + r x'` for the inverse safety factor `x` with the
derivative `x'`. -/
noncomputable def kinkCurrent (x x' : ℝ → ℝ) (r : ℝ) : ℝ := 2 * x r + r * x' r

/-- The energy of the plasma for the displacement `ξ`, with `x` the inverse safety factor. The
helical flux is `r (1 - x) ξ` and the derivative of the current density is `3 x' + r x''`. -/
noncomputable def kinkPlasmaEnergy (a : ℝ) (x x' x'' ξ ξ' : ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..a, (r * ((1 - x r) * ξ r - r * x' r * ξ r + r * (1 - x r) * ξ' r) ^ 2 +
    r * (1 - x r) ^ 2 * ξ r ^ 2 - r ^ 2 * (1 - x r) * (3 * x' r + r * x'' r) * ξ r ^ 2)

/-- The change of the potential energy by a displacement `ξ` with `m = n = 1`, up to a positive
factor. It is the sum of the energy of the plasma, the contribution of the edge of the current
channel and the least energy of the vacuum field up to the wall at `b`. -/
noncomputable def kinkEnergy (a b : ℝ) (x x' x'' ξ ξ' : ℝ → ℝ) : ℝ :=
  kinkPlasmaEnergy a x x' x'' ξ ξ' + a ^ 2 * (1 - x a) * kinkCurrent x x' a * ξ a ^ 2 +
    wallFactor a b * (a * (1 - x a) * ξ a) ^ 2

variable {x x' x'' ξ ξ' : ℝ → ℝ}

/-- The energy is the sum of a nonnegative integral and a term at the edge of the plasma. The latter
depends on the current profile only through the safety factor at the edge. -/
lemma kinkEnergy_eq (hab : a ^ 2 ≠ b ^ 2)
    (hx : ∀ r, HasDerivAt x (x' r) r) (hx' : ∀ r, HasDerivAt x' (x'' r) r) (hx'' : Continuous x'')
    (hξ : ∀ r, HasDerivAt ξ (ξ' r) r) (hξ' : Continuous ξ') :
    kinkEnergy a b x x' x'' ξ ξ' = (∫ r in (0 : ℝ)..a, r ^ 3 * (1 - x r) ^ 2 * ξ' r ^ 2) +
      a ^ 2 * ξ a ^ 2 * (2 * (1 - x a) * (b ^ 2 - a ^ 2 * x a) / (b ^ 2 - a ^ 2)) := by
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun r => (hx r).continuousAt
  have hxc' : Continuous x' := continuous_iff_continuousAt.mpr fun r => (hx' r).continuousAt
  have hξc : Continuous ξ := continuous_iff_continuousAt.mpr fun r => (hξ r).continuousAt
  set g' : ℝ → ℝ := fun r => r * ((1 - x r) * ξ r - r * x' r * ξ r + r * (1 - x r) * ξ' r) ^ 2 +
    r * (1 - x r) ^ 2 * ξ r ^ 2 - r ^ 2 * (1 - x r) * (3 * x' r + r * x'' r) * ξ r ^ 2 -
      r ^ 3 * (1 - x r) ^ 2 * ξ' r ^ 2 with hg'
  have hder : ∀ r ∈ Set.uIcc 0 a, HasDerivAt
      (fun r => r ^ 2 * (1 - x r) * (1 - x r - r * x' r) * ξ r ^ 2) (g' r) r := by
    intro r _
    have h1 := (hx r).const_sub 1
    refine ((((hasDerivAt_pow 2 r).fun_mul h1).fun_mul
      (h1.fun_sub ((hasDerivAt_id r).fun_mul (hx' r)))).fun_mul ((hξ r).fun_pow 2)).congr_deriv ?_
    simp only [hg', id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hgc : Continuous g' := by fun_prop
  have hsq : Continuous fun r => r ^ 3 * (1 - x r) ^ 2 * ξ' r ^ 2 := by fun_prop
  have hint := integral_eq_sub_of_hasDerivAt hder (hgc.intervalIntegrable 0 a)
  have hsplit : kinkPlasmaEnergy a x x' x'' ξ ξ' =
      (∫ r in (0 : ℝ)..a, r ^ 3 * (1 - x r) ^ 2 * ξ' r ^ 2) + ∫ r in (0 : ℝ)..a, g' r := by
    rw [kinkPlasmaEnergy, ← integral_add (hsq.intervalIntegrable 0 a) (hgc.intervalIntegrable 0 a)]
    refine integral_congr fun r _ => ?_
    simp only [hg']
    ring
  have hba : b ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [kinkEnergy, hsplit, hint, kinkCurrent, wallFactor]
  field_simp
  ring

/-!

## C. The stability criterion

-/

/-- The `m = n = 1` mode of a column with the edge safety factor `q > 0` and a wall at the radius
`b` is unstable if and only if `a² / b² < q < 1`. -/
lemma exists_kinkEnergy_neg_iff (ha : 0 < a) (hab : a < b)
    (hx : ∀ r, HasDerivAt x (x' r) r) (hx' : ∀ r, HasDerivAt x' (x'' r) r) (hx'' : Continuous x'')
    {q : ℝ} (hq : 0 < q) (hqa : x a = 1 / q) :
    (∃ ξ ξ' : ℝ → ℝ, (∀ r, HasDerivAt ξ (ξ' r) r) ∧ Continuous ξ' ∧
      kinkEnergy a b x x' x'' ξ ξ' < 0) ↔ a ^ 2 / b ^ 2 < q ∧ q < 1 := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hne : a ^ 2 ≠ b ^ 2 := by linarith
  have hfac : 2 * (1 - x a) * (b ^ 2 - a ^ 2 * x a) / (b ^ 2 - a ^ 2) =
      2 * ((q - 1) * (q * b ^ 2 - a ^ 2)) / (q ^ 2 * (b ^ 2 - a ^ 2)) := by
    rw [hqa]
    field_simp
  have hden : 0 < q ^ 2 * (b ^ 2 - a ^ 2) := by positivity
  rw [div_lt_iff₀ (by positivity : 0 < b ^ 2)]
  constructor
  · rintro ⟨ξ, ξ', hξ, hξ', hneg⟩
    rw [kinkEnergy_eq hne hx hx' hx'' hξ hξ', hfac] at hneg
    have h1 : 0 ≤ ∫ r in (0 : ℝ)..a, r ^ 3 * (1 - x r) ^ 2 * ξ' r ^ 2 :=
      integral_nonneg ha.le fun r hr => by
        have := hr.1
        positivity
    by_contra hcon
    have h2 : 0 ≤ (q - 1) * (q * b ^ 2 - a ^ 2) := by
      rcases lt_or_ge q 1 with h | h
      · have h3 : q * b ^ 2 ≤ a ^ 2 := not_lt.mp fun h3 => hcon ⟨h3, h⟩
        nlinarith
      · have h3 : a ^ 2 ≤ q * b ^ 2 := by nlinarith
        exact mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ a ^ 2 * ξ a ^ 2 * (2 * ((q - 1) * (q * b ^ 2 - a ^ 2)) /
        (q ^ 2 * (b ^ 2 - a ^ 2))) := by positivity
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ => 1, fun _ => 0, fun r => hasDerivAt_const r 1, continuous_const, ?_⟩
    rw [kinkEnergy_eq hne hx hx' hx'' (fun r => hasDerivAt_const r 1) continuous_const, hfac]
    have h3 : (q - 1) * (q * b ^ 2 - a ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have h4 : 2 * ((q - 1) * (q * b ^ 2 - a ^ 2)) / (q ^ 2 * (b ^ 2 - a ^ 2)) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hden
    have h5 : 0 < a ^ 2 := by positivity
    simpa using mul_neg_of_pos_of_neg h5 h4

end Plasma
