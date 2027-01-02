/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
public import Alpha.KineticTheory.KineticEquation.PhaseFlow
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement
import Alpha.Mathematics.ForMathlib.Bathtub
/-!

# The energy available from a rearrangement of phase space

The lowest energy that a rearrangement of the distribution function can reach.

## i. Overview

The motion of particles under an electromagnetic force conserves volume in phase space, so that a
collisionless plasma can only rearrange its distribution function. The measure of the region where
the distribution function exceeds a given value does not change. Among all distribution functions
with the same measures of these regions the kinetic energy is smallest for one that decreases with
the energy. The difference is an upper bound on the energy that the plasma can transfer to the
fields. This is Gardner's bound. The conservation of volume by the motion is a hypothesis here. The
bound has content only for a region of finite volume in space. In an infinite volume the hypotheses
on the state of lowest energy hold only for the distribution function zero.

For a distribution function of the velocity alone, the state of smallest energy is the rearrangement
of the distribution function into a decreasing function of the speed. Distribution functions have
nonnegative extended real values here, and energies can be infinite.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.phaseSpaceEnergy_le_of_measure_eq` : Gardner's bound on phase
  space.
- `ClassicalMechanics.ChargedParticle.IsVlasovSolution.phaseSpaceEnergy_ge` : The bound for
  solutions of the Vlasov equation.
- `ClassicalMechanics.ChargedParticle.velocityEnergy_groundState_le` : The state of smallest energy
  for distribution functions of the velocity.
- `ClassicalMechanics.ChargedParticle.velocityEnergy_le_add_availableEnergy` : The bound on the
  released energy.

## iii. Table of contents

- A. Phase space
- B. Distribution functions of the velocity

## iv. References

* C. S. Gardner, Bound on the energy available from a plasma, Physics of Fluids 6, 839 (1963).
  [ref: gardner_1963]
-/

@[expose] public section

open ClassicalMechanics KineticTheory
open Time Space Electromagnetism MeasureTheory

namespace ClassicalMechanics.ChargedParticle

variable (s : ChargedParticle)

/-!

## A. Phase space

-/

/-- The kinetic energy of particles of species `s` with distribution function `f` in the region `D`
of space. -/
noncomputable def phaseSpaceEnergy (D : Set Space)
    (f : Space × EuclideanSpace ℝ (Fin 3) → ENNReal) : ENNReal :=
  ∫⁻ z, ENNReal.ofReal (s.mass * ‖z.2‖ ^ 2 / 2) * f z ∂((volume.restrict D).prod volume)

/-- Gardner's bound. The parts of phase space in the region `D` where `f` and `g` exceed a given
positive value have the same finite volume. If `g` is a decreasing function of the kinetic energy,
its energy is at most that of `f`. -/
lemma phaseSpaceEnergy_le_of_measure_eq (D : Set Space)
    {f g : Space × EuclideanSpace ℝ (Fin 3) → ENNReal}
    (hf : Measurable f) (hg : Measurable g) (hmono : ∀ z z', g z' < g z → ‖z.2‖ ≤ ‖z'.2‖)
    (hvol : ∀ c ≠ 0, ((volume.restrict D).prod volume) {z | c < g z} =
      ((volume.restrict D).prod volume) {z | c < f z})
    (hfin : ∀ c ≠ 0, ((volume.restrict D).prod volume) {z | c < f z} ≠ ⊤) :
    s.phaseSpaceEnergy D g ≤ s.phaseSpaceEnergy D f := by
  have hm := s.mass_pos
  refine lintegral_mul_le_of_measure_eq (by fun_prop) hf hg (fun z z' h => ?_) hvol hfin
  have h1 := hmono z z' h
  exact ENNReal.ofReal_le_ofReal (by gcongr)

variable {s} {E : ElectricField} {B : MagneticField}
  {Φ : Time → Space × EuclideanSpace ℝ (Fin 3) → Space × EuclideanSpace ℝ (Fin 3)}
  {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The volume of the region where a solution of the Vlasov equation exceeds a given value does not
change. -/
lemma IsVlasovSolution.volume_superlevel_eq
    (hf : s.IsVlasovSolution E B f)
    (hfd : Differentiable ℝ ↿f) (h : s.IsPhaseFlow E B Φ)
    (hE : ∀ t, Differentiable ℝ (E t)) (hB : ∀ t, Differentiable ℝ (B t)) (t : Time) (c : ENNReal) :
    (volume.prod volume) {z : Space × EuclideanSpace ℝ (Fin 3) |
      c < ENNReal.ofReal (f t z.1 z.2)} =
    (volume.prod volume) {z : Space × EuclideanSpace ℝ (Fin 3) |
      c < ENNReal.ofReal (f 0 z.1 z.2)} := by
  have hc : Continuous fun z : Space × EuclideanSpace ℝ (Fin 3) => f t z.1 z.2 :=
    hfd.continuous.comp (continuous_const.prodMk continuous_id)
  have hmeas : MeasurableSet {z : Space × EuclideanSpace ℝ (Fin 3) |
      c < ENNReal.ofReal (f t z.1 z.2)} :=
    measurableSet_lt measurable_const hc.measurable.ennreal_ofReal
  rw [← (h.measurePreserving hE hB t).measure_preimage hmeas.nullMeasurableSet]
  simp only [Set.preimage_ofPred_eq, hf.comp_phaseFlow h]

/-- Gardner's bound for a solution `f` of the Vlasov equation. The particles are in the region `D`
at time zero and at time `t`. The kinetic energy at time `t` is at least that of a distribution
function `g` in this region that decreases with the kinetic energy and has the same volumes of the
superlevel sets as `f` at time zero. -/
lemma IsVlasovSolution.phaseSpaceEnergy_ge
    (hf : s.IsVlasovSolution E B f)
    (hfd : Differentiable ℝ ↿f) (h : s.IsPhaseFlow E B Φ)
    (hE : ∀ t, Differentiable ℝ (E t)) (hB : ∀ t, Differentiable ℝ (B t)) (t : Time) {D : Set Space}
    (hf₀ : ∀ x ∉ D, ∀ v, f 0 x v = 0) (hf₁ : ∀ x ∉ D, ∀ v, f t x v = 0)
    {g : Space × EuclideanSpace ℝ (Fin 3) → ENNReal} (hg : Measurable g)
    (hmono : ∀ z z', g z' < g z → ‖z.2‖ ≤ ‖z'.2‖)
    (hvol : ∀ c ≠ 0, ((volume.restrict D).prod volume) {z | c < g z} =
      ((volume.restrict D).prod volume) {z | c < ENNReal.ofReal (f 0 z.1 z.2)})
    (hfin : ∀ c ≠ 0, ((volume.restrict D).prod volume) {z | c < g z} ≠ ⊤) :
    s.phaseSpaceEnergy D g ≤ s.phaseSpaceEnergy D fun z => ENNReal.ofReal (f t z.1 z.2) := by
  have hrestrict (r : Time) (hr : ∀ x ∉ D, ∀ v, f r x v = 0) (c : ENNReal) :
      ((volume.restrict D).prod volume) {z : Space × EuclideanSpace ℝ (Fin 3) |
        c < ENNReal.ofReal (f r z.1 z.2)} = (volume.prod volume) {z |
          c < ENNReal.ofReal (f r z.1 z.2)} := by
    have hmeasure : (volume.restrict D).prod (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
        (volume.prod volume).restrict (D ×ˢ Set.univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hmeasure]
    refine Measure.restrict_eq_self _ fun z hz => ⟨?_, Set.mem_univ _⟩
    by_contra hzD
    rw [Set.mem_ofPred_eq, hr _ hzD, ENNReal.ofReal_zero] at hz
    exact not_lt_zero hz
  have hvol' (c : ENNReal) (hc : c ≠ 0) : ((volume.restrict D).prod volume) {z | c < g z} =
      ((volume.restrict D).prod volume) {z | c < ENNReal.ofReal (f t z.1 z.2)} := by
    rw [hvol c hc, hrestrict 0 hf₀, hrestrict t hf₁, hf.volume_superlevel_eq hfd h hE hB t]
  have hc : Continuous fun z : Space × EuclideanSpace ℝ (Fin 3) => f t z.1 z.2 :=
    hfd.continuous.comp (continuous_const.prodMk continuous_id)
  refine s.phaseSpaceEnergy_le_of_measure_eq D hc.measurable.ennreal_ofReal hg hmono hvol'
    fun c hc => ?_
  rw [← hvol' c hc]
  exact hfin c hc

/-!

## B. Distribution functions of the velocity

-/

variable (s) {h : EuclideanSpace ℝ (Fin 3) → ENNReal}

/-- The kinetic energy density of particles of species `s` with distribution function `f` of the
velocity. -/
noncomputable def velocityEnergy (f : EuclideanSpace ℝ (Fin 3) → ENNReal) : ENNReal :=
  ∫⁻ v, ENNReal.ofReal (s.mass * ‖v‖ ^ 2 / 2) * f v

/-- The rearrangement of a distribution function into a decreasing function of the speed. -/
noncomputable def groundState (f : EuclideanSpace ℝ (Fin 3) → ENNReal) :
    EuclideanSpace ℝ (Fin 3) → ENNReal := TauCeti.schwarzRearrangement volume f

/-- The rearrangement into a decreasing function of the speed has the smallest energy among the
distribution functions for which the regions above a given value have the same volume. -/
lemma velocityEnergy_groundState_le {f : EuclideanSpace ℝ (Fin 3) → ENNReal} (hh : Measurable h)
    (hvol : ∀ c ≠ 0, volume {v | c < h v} = volume {v | c < f v})
    (hfin : ∀ c ≠ 0, volume {v | c < f v} ≠ ⊤) :
    s.velocityEnergy (groundState f) ≤ s.velocityEnergy h := by
  have hm := s.mass_pos
  refine lintegral_mul_le_of_measure_eq (by fun_prop) hh
    (TauCeti.measurable_schwarzRearrangement volume f) (fun v v' hlt => ?_) (fun c hc => ?_)
    fun c hc => ?_
  · have h1 : ‖v‖ ≤ ‖v'‖ := by
      by_contra! hn
      exact hlt.not_ge (TauCeti.schwarzRearrangement_le_of_norm_le volume f hn.le)
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  · rw [hvol c hc]
    exact TauCeti.addHaar_setOf_lt_schwarzRearrangement volume f c
  · rw [hvol c hc]
    exact hfin c hc

/-- The available energy density, which is the difference between the energy of a distribution
function and that of its rearrangement into a decreasing function of the speed. -/
noncomputable def availableEnergy (f : EuclideanSpace ℝ (Fin 3) → ENNReal) : ENNReal :=
  s.velocityEnergy f - s.velocityEnergy (groundState f)

/-- A volume-preserving rearrangement `f ∘ T` of the velocities cannot release more than the
available energy. -/
lemma velocityEnergy_le_add_availableEnergy {f : EuclideanSpace ℝ (Fin 3) → ENNReal}
    (hf : Measurable f) (hfin : ∀ c ≠ 0, volume {v | c < f v} ≠ ⊤)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : MeasurePreserving T) :
    s.velocityEnergy f ≤ s.velocityEnergy (f ∘ T) + s.availableEnergy f := by
  have h1 : s.velocityEnergy (groundState f) ≤ s.velocityEnergy (f ∘ T) :=
    s.velocityEnergy_groundState_le (hf.comp hT.measurable) (fun c _ =>
      hT.measure_preimage (measurableSet_lt measurable_const hf).nullMeasurableSet) hfin
  rw [availableEnergy]
  exact le_add_tsub.trans (add_le_add_left h1 _)

end ClassicalMechanics.ChargedParticle
