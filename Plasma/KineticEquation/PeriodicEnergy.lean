/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.KineticEquation.VlasovPoisson
public import Plasma.VectorCalculus.BoxEvolution
import ForMathlib.ParametricIntegral
import Plasma.KineticEquation.Casimir
import Plasma.VectorCalculus.FixedTime
/-!

# Conservation of energy in a periodic plasma

The total energy of particles and fields in a periodic cell is constant.

## i. Overview

The energy of a plasma in a cell of a spatially periodic configuration is the kinetic energy of the
particles plus the energy of the fields. It is constant in time for the Vlasov–Maxwell system,
because the energy fluxes through opposite faces of the cell cancel.

In the Vlasov–Poisson system there is no magnetic field and the electric field is `E = -∇ φ`. The
local form of the conservation law then has the energy flux `φ (J + ε₀ ∂E/∂t)` in place of the
Poynting vector, where `J` is the current density. The divergence of `J + ε₀ ∂E/∂t` is zero by the
equation of continuity and Poisson's equation. A uniform background charge does not contribute.

## ii. Key results

- `Plasma.cellEnergy` : The energy in a cell.
- `Plasma.IsVlasovMaxwellSolution.cellEnergy_eq` : The conservation of energy in the Vlasov–Maxwell
  system.
- `Plasma.IsPeriodicVlasovPoissonSolution.energy_conservation` : The local conservation of energy in
  the Vlasov–Poisson system.
- `Plasma.IsPeriodicVlasovPoissonSolution.cellEnergy_eq` : The conservation of energy in the
  Vlasov–Poisson system.

## iii. Table of contents

- A. Smoothness and periodicity of the moments
- B. The energy in a cell
- C. The Vlasov–Maxwell system
- D. The Vlasov–Poisson system

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the Vlasov equation. [ref: nicholson_1983]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory VelocityDistribution

variable {ι : Type} [Fintype ι] {𝓕 : FreeSpace} {s : ι → Species}
  {f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {E : ElectricField} {B : MagneticField}
  {R : ℝ} {L : Fin 3 → ℝ}

/-!

## A. Smoothness and periodicity of the moments

-/

/-- The kinetic energy is a smooth function of the velocity. -/
private lemma contDiff_kineticEnergy' (s : Species) : ContDiff ℝ 1 s.kineticEnergy :=
  (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).div_const 2

/-- A moment is a continuously differentiable function of time and position. -/
lemma HasBoundedVelocities.contDiff_moment {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : HasBoundedVelocities f R) {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 ↿(fun t x => ∫ v, g v * f t x v) := by
  have hF : ContDiff ℝ 1 fun q : (Time × Space) × EuclideanSpace ℝ (Fin 3) =>
      g q.2 * f q.1.1 q.1.2 q.2 :=
    (hg.comp contDiff_snd).mul
      (hf.contDiff.comp (g := ↿f) (f := fun q : (Time × Space) × EuclideanSpace ℝ (Fin 3) =>
        (q.1.1, q.1.2, q.2)) (by fun_prop))
  exact contDiff_integral_of_contDiff_of_isCompact hF (isCompact_closedBall 0 R) fun p v hv => by
    rw [hf.eq_zero p.1 p.2 v (by simpa using hv), mul_zero]

/-- The energy flux is a continuously differentiable function of position. -/
private lemma contDiff_energyFlux (hf : ∀ i, HasBoundedVelocities (f i) R) (t : Time) (j : Fin 3) :
    ContDiff ℝ 1 fun x => (∑ i, energyFlux (f i t x) (s i)) j := by
  have h (x : Space) : (∑ i, energyFlux (f i t x) (s i)) j =
      ∑ i, ∫ v, (s i).kineticEnergy v * v j * f i t x v := by
    simp [energyFlux]
  simp only [h]
  exact ContDiff.sum fun i _ => contDiff_fixedTime ((hf i).contDiff_moment
    (g := fun v => (s i).kineticEnergy v * v j)
      ((contDiff_kineticEnergy' (s i)).mul (by fun_prop))) t

/-- The density of the kinetic energy is a continuously differentiable function. -/
private lemma contDiff_sum_kineticEnergyDensity (hf : ∀ i, HasBoundedVelocities (f i) R) :
    ContDiff ℝ 1 ↿(fun t x => ∑ i, kineticEnergyDensity (f i t x) (s i)) :=
  ContDiff.sum fun i _ => (hf i).contDiff_moment (contDiff_kineticEnergy' (s i))

/-- The energy density of the fields is a continuously differentiable function. -/
private lemma contDiff_fieldEnergyDensity (hE : ContDiff ℝ 1 ↿E) (hB : ContDiff ℝ 1 ↿B) :
    ContDiff ℝ 1 ↿(fieldEnergyDensity 𝓕 E B) :=
  (contDiff_const.mul (hE.inner ℝ hE)).add (contDiff_const.mul (hB.inner ℝ hB))

/-!

## B. The energy in a cell

-/

/-- The sum of the kinetic energy of the particles and the energy of the fields in the cell with
the sides `L j`. -/
noncomputable def cellEnergy (𝓕 : FreeSpace) (s : ι → Species)
    (f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (E : ElectricField) (B : MagneticField)
    (L : Fin 3 → ℝ) (t : Time) : ℝ :=
  (∑ i, ∫ y in Set.Icc 0 L, kineticEnergyDensity (f i t (pointOfCoord y)) (s i)) +
    ∫ y in Set.Icc 0 L, fieldEnergyDensity 𝓕 E B t (pointOfCoord y)

/-- A local conservation law for the energy with a periodic energy flux implies that the energy in a
cell is constant. -/
private lemma cellEnergy_eq_of_local (hf : ∀ i, HasBoundedVelocities (f i) R)
    (hE : ContDiff ℝ 1 ↿E) (hB : ContDiff ℝ 1 ↿B) (hL : 0 ≤ L)
    {Q : Time → Space → EuclideanSpace ℝ (Fin 3)} (hQ : ∀ t j, ContDiff ℝ 1 fun x => Q t x j)
    (hQp : ∀ t, IsBoxPeriodic 0 L (Q t))
    (h : ∀ t x, ∂ₜ (fun t => ∑ i, kineticEnergyDensity (f i t x) (s i) +
      fieldEnergyDensity 𝓕 E B t x) t + (∇ ⬝ Q t) x = 0) (t t' : Time) :
    cellEnergy 𝓕 s f E B L t = cellEnergy 𝓕 s f E B L t' := by
  have hK := contDiff_sum_kineticEnergyDensity (s := s) hf
  have hW := contDiff_fieldEnergyDensity (𝓕 := 𝓕) hE hB
  have h1 (t : Time) : cellEnergy 𝓕 s f E B L t = ∫ y in Set.Icc 0 L,
      (∑ i, kineticEnergyDensity (f i t (pointOfCoord y)) (s i) +
        fieldEnergyDensity 𝓕 E B t (pointOfCoord y)) := by
    rw [cellEnergy, integral_add (integrableOn_box (contDiff_fixedTime hK t).continuous 0 L)
      (integrableOn_box (contDiff_fixedTime hW t).continuous 0 L), integral_finsetSum]
    exact fun i _ => integrableOn_box (contDiff_fixedTime
      ((hf i).contDiff_moment (contDiff_kineticEnergy' (s i))) t).continuous 0 L
  rw [h1, h1]
  refine integral_box_eq_of_continuity (Γ := Q) (hK.add hW) hQ h hL (fun t i y _ => ?_) t t'
  rw [pointOfCoord_update y i ((0 : Fin 3 → ℝ) i) (L i), hQp t i]

/-!

## C. The Vlasov–Maxwell system

-/

/-- The energy in a cell is constant for periodic solutions of the Vlasov–Maxwell system. -/
lemma IsVlasovMaxwellSolution.cellEnergy_eq (h : IsVlasovMaxwellSolution 𝓕 s f E B)
    (hf : ∀ i, HasBoundedVelocities (f i) R) (hE : ContDiff ℝ 1 ↿E) (hB : ContDiff ℝ 1 ↿B)
    (hL : 0 ≤ L) (hfp : ∀ i t, IsBoxPeriodic 0 L (f i t)) (hEp : ∀ t, IsBoxPeriodic 0 L (E t))
    (hBp : ∀ t, IsBoxPeriodic 0 L (B t)) (t t' : Time) :
    cellEnergy 𝓕 s f E B L t = cellEnergy 𝓕 s f E B L t' := by
  refine cellEnergy_eq_of_local hf hE hB hL
    (Q := fun t x => ∑ i, energyFlux (f i t x) (s i) + poyntingVector 𝓕 E B t x) (fun t j => ?_)
    (fun t i x => ?_) (fun t x => h.energy_conservation hf t x) t t'
  · have hS : ContDiff ℝ 1 (poyntingVector 𝓕 E B t) :=
      (contDiff_fun_cross (contDiff_fixedTime hE t) (contDiff_fixedTime hB t)).const_smul _
    exact (contDiff_energyFlux hf t j).add (contDiff_euclidean.mp hS j)
  · simp only [poyntingVector, hfp _ t i x, hEp t i x, hBp t i x]

/-!

## D. The Vlasov–Poisson system

-/

/-- The electric field of a smooth potential. -/
lemma contDiff_electrostaticField {n : ℕ} {φ : Time → Space → ℝ}
    (hφ : ContDiff ℝ (n + 1 : ℕ) ↿φ) : ContDiff ℝ n ↿(electrostaticField φ) := by
  refine contDiff_euclidean.mpr fun j => ?_
  have h : (fun p : Time × Space => (↿(electrostaticField φ) p) j) =
      fun p => -(↿(fun t x => ∂[j] (φ t) x) p) := by
    funext p
    simp [electrostaticField, Function.HasUncurry.uncurry, Space.grad_apply]
  rw [h]
  exact (contDiff_uncurry_space_deriv hφ j).neg

/-- The divergence of a field of the form `φ G`. -/
private lemma div_smul_field {φ : Space → ℝ} {G : Space → EuclideanSpace ℝ (Fin 3)}
    (hφ : Differentiable ℝ φ) (hG : ∀ j, Differentiable ℝ fun x => G x j) (x : Space) :
    (∇ ⬝ fun x => φ x • G x) x = ⟪∇ φ x, G x⟫_ℝ + φ x * (∇ ⬝ G) x := by
  have h (j : Fin 3) : ∂[j] (fun x => φ x * G x j) x =
      φ x * ∂[j] (fun x => G x j) x + G x j * ∂[j] φ x := by
    rw [Space.deriv_eq, fderiv_fun_mul (hφ x) (hG j x)]
    rfl
  simp only [Space.div, PiLp.smul_apply, smul_eq_mul, h, PiLp.inner_apply, Space.grad_apply,
    Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

namespace IsPeriodicVlasovPoissonSolution

variable {ρ₀ : ℝ} {φ : Time → Space → ℝ}

/-- The current density of the particles plus the displacement current `ε₀ ∂E/∂t`. -/
private noncomputable def totalCurrent (𝓕 : FreeSpace) (s : ι → Species)
    (f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) (φ : Time → Space → ℝ) (t : Time)
    (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  kineticCurrentDensity s f t x + 𝓕.ε₀ • ∂ₜ (fun t => electrostaticField φ t x) t

/-- The current density of the particles is continuously differentiable in position. -/
private lemma contDiff_kineticCurrentDensity (hf : ∀ i, HasBoundedVelocities (f i) R) (t : Time) :
    ContDiff ℝ 1 (kineticCurrentDensity s f t) := by
  refine contDiff_euclidean.mpr fun j => ?_
  have h (x : Space) : kineticCurrentDensity s f t x j =
      ∑ i, (s i).charge * particleFlux (f i t x) j := by
    simp [kineticCurrentDensity]
  simp only [h]
  exact ContDiff.sum fun i _ => contDiff_const.mul ((hf i).contDiff_particleFlux t j)

/-- The time derivative of the electrostatic field is continuously differentiable in position. -/
private lemma contDiff_displacement (hφ : ContDiff ℝ 3 ↿φ) (t : Time) :
    ContDiff ℝ 1 fun x => ∂ₜ (fun t => electrostaticField φ t x) t :=
  contDiff_fixedTime (contDiff_uncurry_time_deriv (n := 1)
    (contDiff_electrostaticField (n := 2) hφ)) t

/-- The sum of the current density of the particles and the displacement current is continuously
differentiable in position. -/
private lemma contDiff_totalCurrent (hf : ∀ i, HasBoundedVelocities (f i) R)
    (hφ : ContDiff ℝ 3 ↿φ) (t : Time) : ContDiff ℝ 1 (totalCurrent 𝓕 s f φ t) :=
  (contDiff_kineticCurrentDensity hf t).add ((contDiff_displacement hφ t).const_smul _)

/-- Poisson's equation in terms of the electric field. -/
private lemma div_electrostaticField (h : IsPeriodicVlasovPoissonSolution 𝓕 s ρ₀ L f φ)
    (t : Time) (x : Space) :
    𝓕.ε₀ * (∇ ⬝ electrostaticField φ t) x = kineticChargeDensity s f t x + ρ₀ := by
  rw [← h.poisson]
  have h1 (j : Fin 3) : ∂[j] (fun x => electrostaticField φ t x j) x =
      -∂[j] (∂[j] (φ t)) x := by
    have h2 : (fun x => electrostaticField φ t x j) = fun x => -∂[j] (φ t) x := by
      funext x
      simp [electrostaticField, Space.grad_apply]
    rw [h2, Space.deriv_eq, Space.deriv_eq, fderiv_fun_neg]
    rfl
  simp only [laplacian, Space.div, Space.grad_apply, h1, Finset.sum_neg_distrib]
  ring

/-- The divergence of the current density plus the displacement current is zero. -/
private lemma div_totalCurrent (h : IsPeriodicVlasovPoissonSolution 𝓕 s ρ₀ L f φ)
    (hf : ∀ i, HasBoundedVelocities (f i) R) (hφ : ContDiff ℝ 3 ↿φ) (t : Time) (x : Space) :
    (∇ ⬝ totalCurrent 𝓕 s f φ t) x = 0 := by
  have hE := contDiff_electrostaticField (n := 2) hφ
  have hEj (j : Fin 3) : ContDiff ℝ 2 ↿(fun t x => electrostaticField φ t x j) :=
    contDiff_euclidean.mp hE j
  have hD := contDiff_displacement hφ t
  have hJ := contDiff_kineticCurrentDensity (s := s) hf t
  have hc := charge_conservation (fun i => (h.vlasov i).isKineticSolution)
    (fun i t x => by simp) hf t x
  -- the time derivative of Poisson's equation
  have hdiv : 𝓕.ε₀ * (∇ ⬝ fun x => ∂ₜ (fun t => electrostaticField φ t x) t) x =
      ∂ₜ (fun t => kineticChargeDensity s f t x) t := by
    have h3 (j : Fin 3) : ∂[j] (fun x => (∂ₜ (fun t => electrostaticField φ t x) t) j) x =
        ∂ₜ (fun t => ∂[j] (fun x => electrostaticField φ t x j) x) t := by
      rw [time_deriv_comm_space_deriv (hEj j)]
      congr 1
      funext x
      have hd : DifferentiableAt ℝ (fun t => electrostaticField φ t x) t :=
        ((hE.differentiable two_ne_zero).comp
          (differentiable_id.prodMk (differentiable_const x))) t
      rw [Time.deriv_eq, Time.deriv_eq]
      have h4 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp t hd.hasFDerivAt).fderiv
      exact (congrArg (fun A => A (1 : Time)) h4).symm
    have h5 : ∂ₜ (fun t => kineticChargeDensity s f t x) t =
        ∂ₜ (fun t => 𝓕.ε₀ * (∇ ⬝ electrostaticField φ t) x) t := by
      simp only [h.div_electrostaticField]
      rw [Time.deriv_eq, Time.deriv_eq, fderiv_add_const]
    have hdj (j : Fin 3) : DifferentiableAt ℝ
        (fun t => ∂[j] (fun x => electrostaticField φ t x j) x) t :=
      space_deriv_differentiable_time (hEj j) x t
    rw [h5, Time.deriv_eq]
    simp only [Space.div, h3]
    rw [fderiv_const_mul (DifferentiableAt.fun_sum fun j _ => hdj j),
      fderiv_fun_sum fun j _ => hdj j]
    simp [Time.deriv_eq]
  have hadd := congrFun (Space.div_add (kineticCurrentDensity s f t)
    (𝓕.ε₀ • fun x => ∂ₜ (fun t => electrostaticField φ t x) t) (hJ.differentiable one_ne_zero)
    ((hD.differentiable one_ne_zero).const_smul _)) x
  refine Eq.trans hadd ?_
  rw [Space.div_smul _ _ (hD.differentiable one_ne_zero), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hdiv]
  linarith

/-- The divergence of the flux of kinetic energy of all species is the sum of the divergences. -/
private lemma div_sum_energyFlux (hf : ∀ i, HasBoundedVelocities (f i) R) (t : Time)
    (x : Space) :
    (∇ ⬝ fun x => ∑ i, energyFlux (f i t x) (s i)) x =
      ∑ i, (∇ ⬝ fun x => energyFlux (f i t x) (s i)) x := by
  have hQj (i : ι) (j : Fin 3) : Differentiable ℝ fun x => energyFlux (f i t x) (s i) j :=
    (hf i).differentiable_moment_space (g := fun v => (s i).kineticEnergy v * v j)
      ((contDiff_kineticEnergy' (s i)).mul (by fun_prop)) t
  simp only [Space.div, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Space.deriv_eq, fderiv_fun_sum fun i _ => hQj i j x]
  simp [Space.deriv_eq]

/-- The local conservation of energy in the Vlasov–Poisson system. The energy flux is the flux of
the kinetic energy plus the product of the potential and the sum of the current density and the
displacement current. -/
lemma energy_conservation (h : IsPeriodicVlasovPoissonSolution 𝓕 s ρ₀ L f φ)
    (hf : ∀ i, HasBoundedVelocities (f i) R) (hφ : ContDiff ℝ 3 ↿φ) (t : Time) (x : Space) :
    ∂ₜ (fun t => ∑ i, kineticEnergyDensity (f i t x) (s i) +
        fieldEnergyDensity 𝓕 (electrostaticField φ) 0 t x) t +
      (∇ ⬝ fun x => ∑ i, energyFlux (f i t x) (s i) + φ t x •
        (kineticCurrentDensity s f t x + 𝓕.ε₀ • ∂ₜ (fun t => electrostaticField φ t x) t)) x =
          0 := by
  have hφt : ContDiff ℝ 1 (φ t) := (contDiff_fixedTime hφ t).of_le (by norm_num)
  have hEt : DifferentiableAt ℝ (fun t => electrostaticField φ t x) t :=
    (((contDiff_electrostaticField (n := 2) hφ).differentiable two_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const x))) t
  have hcur := contDiff_totalCurrent (𝓕 := 𝓕) (s := s) hf hφ t
  have hK (i : ι) : DifferentiableAt ℝ (fun t => kineticEnergyDensity (f i t x) (s i)) t :=
    (hf i).differentiable_moment_time (contDiff_kineticEnergy' (s i)) x t
  have h0t : DifferentiableAt ℝ (fun t : Time => (0 : MagneticField) t x) t :=
    differentiableAt_const (0 : EuclideanSpace ℝ (Fin 3))
  have hW : DifferentiableAt ℝ
      (fun t => fieldEnergyDensity 𝓕 (electrostaticField φ) 0 t x) t :=
    ((hEt.inner ℝ hEt).const_mul _).add ((h0t.inner ℝ h0t).const_mul _)
  -- the rate of change of the energy density
  have h1 : ∂ₜ (fun t => ∑ i, kineticEnergyDensity (f i t x) (s i) +
      fieldEnergyDensity 𝓕 (electrostaticField φ) 0 t x) t =
        ∑ i, ∂ₜ (fun t => kineticEnergyDensity (f i t x) (s i)) t +
          𝓕.ε₀ * ⟪electrostaticField φ t x, ∂ₜ (fun t => electrostaticField φ t x) t⟫_ℝ := by
    have h2 := deriv_fieldEnergyDensity (𝓕 := 𝓕) hEt h0t
    have h3 : ⟪(0 : MagneticField) t x, ∂ₜ (fun t => (0 : MagneticField) t x) t⟫_ℝ = 0 :=
      inner_zero_left _
    rw [h3, mul_zero, add_zero] at h2
    rw [← h2, Time.deriv_eq, fderiv_fun_add (DifferentiableAt.fun_sum fun i _ => hK i) hW,
      fderiv_fun_sum fun i _ => hK i]
    simp [Time.deriv_eq]
  -- the divergence of the energy flux
  have hadd := congrFun (Space.div_add (fun x => ∑ i, energyFlux (f i t x) (s i))
    (fun x => φ t x • totalCurrent 𝓕 s f φ t x)
    (differentiable_euclidean.mpr fun j => (contDiff_energyFlux hf t j).differentiable one_ne_zero)
    ((hφt.smul hcur).differentiable one_ne_zero)) x
  rw [Pi.add_apply, div_sum_energyFlux hf, div_smul_field (hφt.differentiable one_ne_zero)
    (fun j => (contDiff_euclidean.mp hcur j).differentiable one_ne_zero),
    h.div_totalCurrent hf hφ, mul_zero, add_zero] at hadd
  have hbal (i : ι) := (h.vlasov i).isKineticSolution.energy_balance (hf i) t x
  simp only [mul_zero, integral_zero, add_zero] at hbal
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hbal i
  rw [Finset.sum_add_distrib] at hsum
  have hJ : ∑ i, (s i).charge * ⟪electrostaticField φ t x, particleFlux (f i t x)⟫_ℝ =
      ⟪electrostaticField φ t x, kineticCurrentDensity s f t x⟫_ℝ := by
    simp only [kineticCurrentDensity, inner_sum, real_inner_smul_right]
  have hgrad : ⟪∇ (φ t) x, totalCurrent 𝓕 s f φ t x⟫_ℝ =
      -(⟪electrostaticField φ t x, kineticCurrentDensity s f t x⟫_ℝ +
        𝓕.ε₀ * ⟪electrostaticField φ t x, ∂ₜ (fun t => electrostaticField φ t x) t⟫_ℝ) := by
    have hg : ∇ (φ t) x = -electrostaticField φ t x := by simp [electrostaticField]
    rw [hg, totalCurrent, inner_neg_left, inner_add_right, real_inner_smul_right]
  rw [h1]
  refine (congrArg (_ + ·) hadd).trans ?_
  rw [hgrad]
  linarith

/-- The electric field of a periodic potential is periodic. -/
lemma isBoxPeriodic_electrostaticField (h : IsPeriodicVlasovPoissonSolution 𝓕 s ρ₀ L f φ)
    (t : Time) : IsBoxPeriodic 0 L (electrostaticField φ t) := fun i x => by
  have hp : IsBoxPeriodic 0 L (φ t) := fun i x => by
    simpa using h.periodic_potential t x i
  ext j
  have hj := hp.space_deriv j i x
  simp only [electrostaticField, PiLp.neg_apply, Space.grad_apply, hj]

/-- The energy in a cell is constant for solutions of the periodic Vlasov–Poisson system. -/
lemma cellEnergy_eq (h : IsPeriodicVlasovPoissonSolution 𝓕 s ρ₀ L f φ)
    (hf : ∀ i, HasBoundedVelocities (f i) R) (hφ : ContDiff ℝ 3 ↿φ) (hL : 0 ≤ L) (t t' : Time) :
    cellEnergy 𝓕 s f (electrostaticField φ) 0 L t =
      cellEnergy 𝓕 s f (electrostaticField φ) 0 L t' := by
  have hEp := h.isBoxPeriodic_electrostaticField
  have hfp (i : ι) (t : Time) : IsBoxPeriodic 0 L (f i t) := fun j x => by
    funext v
    simpa using h.periodic_distribution i t x v j
  refine cellEnergy_eq_of_local hf
    ((contDiff_electrostaticField (n := 2) hφ).of_le (by norm_num)) contDiff_const hL
    (fun t j => ?_) (fun t i x => ?_) (fun t x => h.energy_conservation hf hφ t x) t t'
  · exact (contDiff_energyFlux hf t j).add (contDiff_euclidean.mp
      (((contDiff_fixedTime hφ t).of_le (by norm_num)).smul
        (contDiff_totalCurrent (𝓕 := 𝓕) (s := s) hf hφ t)) j)
  · have h1 : φ t (x + (L i - (0 : Fin 3 → ℝ) i) • basis i) = φ t x := by
      simpa using h.periodic_potential t x i
    simp only [kineticCurrentDensity, hfp _ t i x, h1, fun t => hEp t i x]

end IsPeriodicVlasovPoissonSolution

end Plasma
