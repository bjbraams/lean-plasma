/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.Relativity.Special.ChargedParticle.Momentum
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
/-!

# Runaway electrons

Electrons above a critical speed are accelerated without limit by an electric field.

## i. Overview

An electric field accelerates an electron with the force `F`. Collisions slow a fast electron down
with a drag that decreases with the speed as `C / v²`. The forces balance at the critical speed
`√(C / F)`. A slower electron loses speed. A faster electron gains speed without bound.

The speed of a relativistic electron is less than the speed of light `c`, and the drag is always
more than `C / c²`. No electron runs away if the force is at most `C / c²`. For a larger force
electrons are accelerated exactly if their momentum exceeds the critical momentum
`m √(C / (F - C / c²))`. The momentum is here the positive magnitude of the momentum.

## ii. Key results

- `Plasma.runawaySpeed` : The critical speed.
- `Plasma.runaway_net_force_pos_iff` : Electrons above the critical speed are accelerated.
- `Plasma.runaway_lower_bound` : The speed of a runaway electron increases without bound.
- `Plasma.norm_relativisticVelocity_eq` : The speed of a particle as a function of the magnitude of
  its momentum.
- `Plasma.relativistic_net_force_neg` : The critical field below which no electron runs away.
- `Plasma.relativistic_net_force_pos_iff` : Above the critical field the electrons above a critical
  momentum are accelerated.
- `Plasma.exists_runaway_momentum_iff` : Some electrons are accelerated exactly above the critical
  field.

## iii. Table of contents

- A. Nonrelativistic electrons
- B. Relativistic electrons

## iv. References

* H. Dreicer, Electron and ion runaway in a fully ionized gas. [ref: dreicer_1959]
* J. W. Connor and R. J. Hastie, Relativistic limitations on runaway electrons.
  [ref: connor_hastie_1975]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Set

/-!

## A. Nonrelativistic electrons

-/

/-- The critical speed `√(C / F)` for the force `F` and the drag `C / v²`. -/
noncomputable def runawaySpeed (C F : ℝ) : ℝ := √(C / F)

variable {C F : ℝ}

/-- The force exceeds the drag if and only if the speed exceeds the critical speed. -/
lemma runaway_net_force_pos_iff (hF : 0 < F) {v : ℝ} (hv : 0 < v) :
    0 < F - C / v ^ 2 ↔ runawaySpeed C F < v := by
  rw [runawaySpeed, Real.sqrt_lt' hv, sub_pos, div_lt_iff₀ (by positivity), div_lt_iff₀ hF,
    mul_comm]

/-- The drag exceeds the force if and only if the speed is below the critical speed. -/
lemma runaway_net_force_neg_iff (hF : 0 < F) {v : ℝ} (hv : 0 < v) :
    F - C / v ^ 2 < 0 ↔ v < runawaySpeed C F := by
  rw [runawaySpeed, Real.lt_sqrt hv.le, sub_neg, lt_div_iff₀ (by positivity), lt_div_iff₀ hF,
    mul_comm]

/-- An electron with an initial speed above the critical speed gains speed at least at its initial
rate. Its speed increases without bound. -/
lemma runaway_lower_bound (hC : 0 ≤ C) (hF : 0 < F) {m : ℝ} (hm : 0 < m) {v : ℝ → ℝ}
    (hv : ∀ t, 0 ≤ t → HasDerivAt v ((F - C / v t ^ 2) / m) t) (h₀ : runawaySpeed C F < v 0)
    {t : ℝ} (ht : 0 ≤ t) : v 0 + (F - C / v 0 ^ 2) / m * t ≤ v t := by
  have hv₀ : 0 < v 0 := (Real.sqrt_nonneg _).trans_lt h₀
  have ha : 0 < (F - C / v 0 ^ 2) / m := div_pos ((runaway_net_force_pos_iff hF hv₀).mpr h₀) hm
  have hstay (s : ℝ) (hs : 0 ≤ s) : v 0 ≤ v s := by
    have h := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := s) (f := fun s => -v s)
      (B := fun _ => -v 0) (B' := fun _ => 0)
      (fun r hr => (hv r hr.1).fun_neg.continuousAt.continuousWithinAt)
      (fun r hr => (hv r hr.1).fun_neg.hasDerivWithinAt) le_rfl (fun r => hasDerivAt_const r _)
      (fun r _ hr => by rw [neg_inj.mp hr]; exact neg_neg_of_pos ha) ⟨hs, le_rfl⟩
    exact neg_le_neg_iff.mp h
  have hmono : MonotoneOn (fun s => v s - (F - C / v 0 ^ 2) / m * s) (Ici 0) := by
    have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun s => v s - (F - C / v 0 ^ 2) / m * s)
        ((F - C / v s ^ 2) / m - (F - C / v 0 ^ 2) / m) s := by
      refine ((hv s hs).fun_sub ((hasDerivAt_id s).const_mul _)).congr_deriv ?_
      rw [mul_one]
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    have hs' : 0 ≤ s := interior_subset hs
    have := hstay s hs'
    rw [(hd s hs').deriv, sub_nonneg]
    gcongr
  have h := hmono self_mem_Ici ht ht
  simp only [mul_zero, sub_zero] at h
  linarith

/-!

## B. Relativistic electrons

-/

/-- The speed `c p / √(m² c² + p²)` of a particle with rest mass `m` and a momentum of magnitude
`p ≥ 0`. -/
noncomputable def relativisticSpeed (m c p : ℝ) : ℝ := c * p / √(m ^ 2 * c ^ 2 + p ^ 2)

/-- The speed of a particle of species `s` with the momentum `p` is the relativistic speed that
belongs to the magnitude of the momentum. -/
lemma norm_relativisticVelocity_eq (s : ChargedParticle) (c : SpeedOfLight)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖s.relativisticVelocity c p‖ = relativisticSpeed s.mass c ‖p‖ := by
  have hm := s.mass_pos
  have hc := c.pos
  have hg := s.lorentzFactor_pos c p
  have h : √(s.mass ^ 2 * c ^ 2 + ‖p‖ ^ 2) = s.lorentzFactor c p * (s.mass * c) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, s.lorentzFactor_sq]
    field_simp
  rw [relativisticSpeed, h, ChargedParticle.relativisticVelocity, norm_smul, norm_inv,
    Real.norm_of_nonneg (by positivity)]
  field_simp

variable {m c p : ℝ}

/-- The speed of a particle with positive rest mass is less than the speed of light. -/
lemma relativisticSpeed_lt (hm : 0 < m) (hc : 0 < c) : relativisticSpeed m c p < c := by
  have h : 0 < m ^ 2 * c ^ 2 + p ^ 2 := by positivity
  rw [relativisticSpeed, div_lt_iff₀ (Real.sqrt_pos.mpr h)]
  refine mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt ?_) hc
  linarith [mul_pos (pow_pos hm 2) (pow_pos hc 2)]

/-- The speed of a particle with positive momentum is positive. -/
lemma relativisticSpeed_pos (hm : 0 < m) (hc : 0 < c) (hp : 0 < p) :
    0 < relativisticSpeed m c p := by
  rw [relativisticSpeed]
  positivity

/-- If the force is at most `C / c²`, then the drag exceeds the force at each positive momentum. No
electron runs away. -/
lemma relativistic_net_force_neg (hC : 0 < C) (hm : 0 < m) (hc : 0 < c) (hF : F ≤ C / c ^ 2)
    (hp : 0 < p) : F - C / relativisticSpeed m c p ^ 2 < 0 := by
  have h1 := relativisticSpeed_pos hm hc hp
  have h2 := relativisticSpeed_lt (p := p) hm hc
  have h3 : C / c ^ 2 < C / relativisticSpeed m c p ^ 2 := by gcongr
  linarith

/-- The drag on a relativistic electron is the sum of its limit `C / c²` for large momentum and a
term that decreases with the momentum. -/
lemma relativistic_drag_eq (hm : 0 < m) (hc : 0 < c) (hp : 0 < p) :
    C / relativisticSpeed m c p ^ 2 = C / c ^ 2 + C * m ^ 2 / p ^ 2 := by
  rw [relativisticSpeed, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The critical momentum `m √(C / (F - C / c²))` for the force `F` and the drag `C / v²`. It is
used for `F > C / c²`. -/
noncomputable def relativisticRunawayMomentum (m c C F : ℝ) : ℝ := m * √(C / (F - C / c ^ 2))

/-- If the force exceeds `C / c²`, then it exceeds the drag exactly at the momenta above the
critical momentum. -/
lemma relativistic_net_force_pos_iff (hm : 0 < m) (hc : 0 < c) (hF : C / c ^ 2 < F) (hp : 0 < p) :
    0 < F - C / relativisticSpeed m c p ^ 2 ↔ relativisticRunawayMomentum m c C F < p := by
  have hg : 0 < F - C / c ^ 2 := sub_pos.mpr hF
  rw [relativistic_drag_eq hm hc hp, relativisticRunawayMomentum, ← lt_div_iff₀' hm,
    Real.sqrt_lt' (by positivity), div_pow, div_lt_div_iff₀ hg (by positivity), ← sub_sub, sub_pos,
    div_lt_iff₀ (by positivity), mul_comm (p ^ 2)]

/-- An electric field accelerates electrons of some momentum if and only if the force exceeds
`C / c²`. -/
lemma exists_runaway_momentum_iff (hC : 0 < C) (hm : 0 < m) (hc : 0 < c) :
    (∃ p, 0 < p ∧ 0 < F - C / relativisticSpeed m c p ^ 2) ↔ C / c ^ 2 < F := by
  constructor
  · rintro ⟨p, hp, h⟩
    by_contra hF
    exact absurd h (relativistic_net_force_neg hC hm hc (not_lt.mp hF) hp).not_gt
  · intro h
    have h0 : 0 ≤ relativisticRunawayMomentum m c C F := mul_nonneg hm.le (Real.sqrt_nonneg _)
    have hp : 0 < relativisticRunawayMomentum m c C F + 1 := by linarith
    exact ⟨_, hp, (relativistic_net_force_pos_iff hm hc h hp).mpr (lt_add_one _)⟩

end Plasma
