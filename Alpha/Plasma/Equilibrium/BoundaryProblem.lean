/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Equilibrium.GradShafranov
public import Alpha.Plasma.MagneticSurface.StraightFieldLine
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Alpha.Mathematics.ForMathlib.MixedPartials
import Mathlib.Analysis.Calculus.DerivativeTest
/-!

# Boundary problems for the Grad–Shafranov equation and X-points

The fixed-boundary and the free-boundary problem and the properties of an X-point.

## i. Overview

In the fixed-boundary problem the region `Ω` of the plasma in the half plane `R > 0` is given. The
flux function satisfies the Grad–Shafranov equation in `Ω` and has a constant value on the boundary.

In the free-boundary problem the currents in external conductors are given and the region of the
plasma is part of the solution. The flux function satisfies the Grad–Shafranov equation in the
plasma and `Δ*ψ = -μ₀ R J` with the external current density `J` outside the plasma. It is
continuously differentiable across the boundary, so that there is no toroidal surface current, and
it vanishes on the axis and at infinity. The pressure is zero at the edge of the plasma. The
toroidal field function outside the plasma is its value `G(ψb)` at the edge, so that there is no
poloidal surface current either. The sign of `ψ` is such that its value is largest inside the
plasma. The plasma is limited if its boundary touches the wall of the chamber. It is diverted if the
poloidal field vanishes at a point of its boundary. At such a point the current density may have a
jump, and then the second derivatives of `ψ` do not exist there.

An X-point is a point with `∇ψ = 0` at which the determinant of the second derivatives of `ψ` is
negative. The poloidal field vanishes there, and the flux function has a saddle point. The inverse
Jacobian `∇ψ ⬝ (∇θ ⨯ ∇ζ)` of flux coordinates is zero for all angles `θ` and `ζ`, so that `ψ` is
not a coordinate near an X-point.

## ii. Key results

- `Plasma.IsFixedBoundarySolution`, `Plasma.IsFreeBoundarySolution` : The boundary problems.
- `Plasma.IsFreeBoundarySolution.isFixedBoundarySolution` : The relation between them.
- `Plasma.IsXPoint` : X-points of the flux function.
- `Plasma.IsXPoint.not_isLocalExtr` : An X-point is a saddle point.
- `Plasma.IsXPoint.inverseJacobian_eq_zero` : The flux coordinates degenerate.
- `Plasma.solovev_isXPoint` : The X-points of a Solov'ev solution.

## iii. Table of contents

- A. The boundary problems
- B. X-points
- C. The X-points of a Solov'ev solution

## iv. References

* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
* S. Jardin, Computational Methods in Plasma Physics. [ref: jardin_2010]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open Filter InnerProductSpace Matrix Space Topology

/-!

## A. The boundary problems

-/

/-- The flux function `ψ` is a solution of the fixed-boundary problem in the region `Ω` for the
pressure `P(ψ)` and the toroidal field function `G(ψ)`, with the value `ψb` on the boundary. -/
structure IsFixedBoundarySolution (𝓕 : FreeSpace) (P G : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (ψb : ℝ)
    (ψ : ℝ → ℝ → ℝ) : Prop where
  /-- The region of the plasma is open. -/
  isOpen : IsOpen Ω
  /-- The region of the plasma is bounded. -/
  isBounded : Bornology.IsBounded Ω
  /-- The closure of the region lies in the half-plane `R > 0`. -/
  radius_pos : ∀ x ∈ closure Ω, 0 < x.1
  /-- The flux function is twice continuously differentiable in the region. -/
  contDiffOn : ContDiffOn ℝ 2 (Function.uncurry ψ) Ω
  /-- The flux function is continuous on the closure of the region. -/
  continuousOn : ContinuousOn (Function.uncurry ψ) (closure Ω)
  /-- The pressure is differentiable at the values of the flux function in the plasma. -/
  differentiableAt_pressure : ∀ x ∈ Ω, DifferentiableAt ℝ P (ψ x.1 x.2)
  /-- The toroidal field function is differentiable at the values of the flux function in the
  plasma. -/
  differentiableAt_toroidalField : ∀ x ∈ Ω, DifferentiableAt ℝ G (ψ x.1 x.2)
  /-- The Grad–Shafranov equation `Δ* ψ = -μ₀ R² P'(ψ) - G(ψ) G'(ψ)` in the region. -/
  equation : ∀ x ∈ Ω, gradShafranovOperator ψ x.1 x.2 =
    -(𝓕.μ₀ * x.1 ^ 2 * deriv P (ψ x.1 x.2)) - G (ψ x.1 x.2) * deriv G (ψ x.1 x.2)
  /-- The flux function has the value `ψb` on the boundary of the region. -/
  boundary : ∀ x ∈ frontier Ω, ψ x.1 x.2 = ψb

/-- The flux function `ψ` and the region `Ω` of the plasma are a solution of the free-boundary
problem in the chamber `W` with the density `J` of the external toroidal current. The values
of `J` in the plasma do not enter. -/
structure IsFreeBoundarySolution (𝓕 : FreeSpace) (P G : ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (W Ω : Set (ℝ × ℝ)) (ψb : ℝ)
    (ψ : ℝ → ℝ → ℝ) : Prop where
  /-- The region of the plasma is open. -/
  isOpen : IsOpen Ω
  /-- The region of the plasma is connected. -/
  isConnected : IsConnected Ω
  /-- The region of the plasma is bounded. -/
  isBounded : Bornology.IsBounded Ω
  /-- The closure of the region lies in the half-plane `R > 0`. -/
  radius_pos : ∀ x ∈ closure Ω, 0 < x.1
  /-- The chamber is closed. -/
  isClosed_chamber : IsClosed W
  /-- The closure of the region lies in the chamber. -/
  subset_chamber : closure Ω ⊆ W
  /-- The flux function is continuously differentiable in the half-plane `R > 0`. -/
  contDiffOn : ContDiffOn ℝ 1 (Function.uncurry ψ) {x | 0 < x.1}
  /-- The flux function is twice continuously differentiable in the plasma. -/
  contDiffOn_plasma : ContDiffOn ℝ 2 (Function.uncurry ψ) Ω
  /-- The pressure is differentiable at the values of the flux function in the plasma. -/
  differentiableAt_pressure : ∀ x ∈ Ω, DifferentiableAt ℝ P (ψ x.1 x.2)
  /-- The toroidal field function is differentiable at the values of the flux function in the
  plasma. -/
  differentiableAt_toroidalField : ∀ x ∈ Ω, DifferentiableAt ℝ G (ψ x.1 x.2)
  /-- The pressure is zero at the edge of the plasma. -/
  pressure_edge : P ψb = 0
  /-- The Grad–Shafranov equation `Δ* ψ = -μ₀ R² P'(ψ) - G(ψ) G'(ψ)` in the plasma. -/
  equation_plasma : ∀ x ∈ Ω, gradShafranovOperator ψ x.1 x.2 =
    -(𝓕.μ₀ * x.1 ^ 2 * deriv P (ψ x.1 x.2)) - G (ψ x.1 x.2) * deriv G (ψ x.1 x.2)
  /-- The flux function is twice continuously differentiable outside the plasma. -/
  contDiffOn_vacuum : ContDiffOn ℝ 2 (Function.uncurry ψ) ({x | 0 < x.1} \ closure Ω)
  /-- The equation `Δ* ψ = -μ₀ R J` with the external current outside the plasma. -/
  equation_vacuum : ∀ x, 0 < x.1 → x ∉ closure Ω →
    gradShafranovOperator ψ x.1 x.2 = -(𝓕.μ₀ * x.1 * J x.1 x.2)
  /-- The flux function is greater than `ψb` in the plasma. -/
  lt_of_mem : ∀ x ∈ Ω, ψb < ψ x.1 x.2
  /-- The flux function has the value `ψb` on the boundary of the plasma. -/
  boundary : ∀ x ∈ frontier Ω, ψ x.1 x.2 = ψb
  /-- The flux function tends to zero at the axis `R = 0`. -/
  axis : ∀ Z, Tendsto (Function.uncurry ψ) (𝓝[{x | 0 < x.1}] (0, Z)) (𝓝 0)
  /-- The flux function tends to zero at infinity in the half-plane `R > 0`. -/
  infinity : Tendsto (Function.uncurry ψ) (cocompact (ℝ × ℝ) ⊓ 𝓟 {x | 0 < x.1}) (𝓝 0)

/-- A solution of the free-boundary problem is a solution of the fixed-boundary problem in the
region of the plasma. -/
lemma IsFreeBoundarySolution.isFixedBoundarySolution {𝓕 : FreeSpace} {P G : ℝ → ℝ} {J : ℝ → ℝ → ℝ}
    {W Ω : Set (ℝ × ℝ)} {ψb : ℝ} {ψ : ℝ → ℝ → ℝ} (h : IsFreeBoundarySolution 𝓕 P G J W Ω ψb ψ) :
    IsFixedBoundarySolution 𝓕 P G Ω ψb ψ where
  isOpen := h.isOpen
  isBounded := h.isBounded
  radius_pos := h.radius_pos
  contDiffOn := h.contDiffOn_plasma
  continuousOn := h.contDiffOn.continuousOn.mono h.radius_pos
  differentiableAt_pressure := h.differentiableAt_pressure
  differentiableAt_toroidalField := h.differentiableAt_toroidalField
  equation := h.equation_plasma
  boundary := h.boundary

/-!

## B. X-points

-/

/-- The point `(R, Z)` is an X-point of the flux function. The gradient vanishes and the determinant
of the second derivatives is negative. -/
structure IsXPoint (ψ : ℝ → ℝ → ℝ) (R Z : ℝ) : Prop where
  /-- The derivative with respect to `R` vanishes. -/
  deriv_radius : deriv (fun r => ψ r Z) R = 0
  /-- The derivative with respect to `Z` vanishes. -/
  deriv_height : deriv (ψ R) Z = 0
  /-- The determinant `ψ_RR ψ_ZZ - ψ_RZ²` of the second derivatives is negative. -/
  hessian_neg : deriv (fun r => deriv (fun r => ψ r Z) r) R * deriv (deriv (ψ R)) Z -
    deriv (fun r => deriv (ψ r) Z) R ^ 2 < 0
  /-- The flux function is twice continuously differentiable at the point. -/
  contDiffAt : ContDiffAt ℝ 2 (Function.uncurry ψ) (R, Z)

/-- The plasma is limited. Its boundary touches the wall of the chamber. -/
def IsLimited (W Ω : Set (ℝ × ℝ)) : Prop := (frontier Ω ∩ frontier W).Nonempty

/-- The plasma is diverted. The gradient of the flux function, and with it the poloidal field,
vanishes at a point of the boundary. The second derivatives need not exist there, because the
current density may have a jump at the edge of the plasma. -/
def IsDiverted (ψ : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ x ∈ frontier Ω, deriv (fun r => ψ r x.2) x.1 = 0 ∧ deriv (ψ x.1) x.2 = 0

/-- A plasma with an X-point on its boundary is diverted. -/
lemma IsXPoint.isDiverted {ψ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {R Z : ℝ} (h : IsXPoint ψ R Z)
    (hΩ : (R, Z) ∈ frontier Ω) : IsDiverted ψ Ω :=
  ⟨(R, Z), hΩ, h.deriv_radius, h.deriv_height⟩

namespace IsXPoint

variable {ψ : ℝ → ℝ → ℝ} {R Z : ℝ}

/-- The poloidal magnetic field vanishes at an X-point. -/
lemma field_eq {B : Space → EuclideanSpace ℝ (Fin 3)} {F : ℝ → ℝ → ℝ} (h : IsXPoint ψ R Z)
    (hB : IsAxisymmetricField B ψ F) (hR : 0 < R) (φ : ℝ) :
    B (cylindricalPoint R φ Z) = (F R Z / R) • azimuthalUnit φ := by
  rw [hB R φ Z hR, h.deriv_radius, h.deriv_height]
  simp

/-- At an X-point the inverse Jacobian `∇ψ ⬝ (∇θ ⨯ ∇ζ)` is zero for all angles `θ` and `ζ`. -/
lemma inverseJacobian_eq_zero {Φ : Space → ℝ} (h : IsXPoint ψ R Z) (hR : 0 < R) {φ : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (cylindricalPoint R φ Z))
    (hΦψ : ∀ R φ Z, 0 < R → Φ (cylindricalPoint R φ Z) = ψ R Z) (gθ gζ : EuclideanSpace ℝ (Fin 3)) :
    inverseJacobian (∇ Φ (cylindricalPoint R φ Z)) gθ gζ = 0 := by
  have e1 : (fun r => Φ (cylindricalPoint r φ Z)) =ᶠ[𝓝 R] fun r => ψ r Z :=
    (lt_mem_nhds hR).mono fun r hr => hΦψ r φ Z hr
  have e2 : (fun z => Φ (cylindricalPoint R φ z)) = ψ R := funext fun z => hΦψ R φ z hR
  have e3 : (fun φ => Φ (cylindricalPoint R φ Z)) = fun _ => ψ R Z :=
    funext fun φ => hΦψ R φ Z hR
  have h1 : ∇ Φ (cylindricalPoint R φ Z) = 0 := by
    rw [grad_cylindrical hR.ne' hΦ, e1.deriv_eq, e2, e3, h.deriv_radius, h.deriv_height]
    simp
  rw [h1, inverseJacobian, inner_zero_left]

/-- A function with a negative second derivative at a critical point has no local minimum there. -/
private lemma not_isLocalMin_of_deriv_neg {f : ℝ → ℝ} (h1 : deriv f 0 = 0)
    (h2 : deriv (deriv f) 0 < 0) (hc : ContinuousAt f 0) : ¬IsLocalMin f 0 := by
  intro hmin
  have hmax : IsLocalMax f 0 := isLocalMax_of_deriv_deriv_neg h2 h1 hc
  have hconst : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hmin, hmax] with t h3 h4 using le_antisymm h4 h3
  have h5 : deriv f =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hconst.eventually_nhds] with t ht
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => f 0) ht, _root_.deriv_const]
  rw [h5.deriv_eq] at h2
  simp at h2

/-- A function whose second derivative is negative in some direction at a critical point has no
local minimum there. -/
private lemma not_isLocalMin_of_fderiv_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x w : E} (hf : ContDiffAt ℝ 2 f x) (h1 : fderiv ℝ f x = 0)
    (h2 : fderiv ℝ (fderiv ℝ f) x w w < 0) : ¬IsLocalMin f x := by
  intro hmin
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hl : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
  have hx : x + (0 : ℝ) • w = x := by simp
  have h3 : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
    have := hl.continuousAt.tendsto
    rwa [hx] at this
  have hd : ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun t : ℝ => f (x + t • w)) (fderiv ℝ f (x + t • w) w) t := by
    filter_upwards [h3.eventually (hf.eventually (by simp))] with t ht
    refine (ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t ?_
    simpa using ((hasDerivAt_id' t).smul_const w).const_add x
  have hd1 : deriv (fun t : ℝ => f (x + t • w)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (x + t • w) w :=
    hd.mono fun t ht => ht.deriv
  have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • w) w)
      (fderiv ℝ (fderiv ℝ f) x w w) 0 := by
    have h4 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • w) := by
      rw [hx]
      exact hD.hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt).comp_hasDerivAt 0
      (h4.comp_hasDerivAt 0 hl)
  refine not_isLocalMin_of_deriv_neg (f := fun t : ℝ => f (x + t • w)) ?_ ?_
    hd.self_of_nhds.continuousAt ?_
  · rw [hd1.self_of_nhds]
    simp [h1]
  · rw [hd1.deriv_eq, hd2.deriv]
    exact h2
  · simpa [IsLocalMin, IsMinFilter] using h3.eventually hmin

/-- The partial derivatives of a function of two variables near a point where it has two continuous
derivatives. -/
private lemma eventually_hasDerivAt {ψ : ℝ → ℝ → ℝ} {R Z : ℝ}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (R, Z)) : ∀ᶠ y : ℝ × ℝ in 𝓝 (R, Z),
      HasDerivAt (fun r => ψ r y.2) (fderiv ℝ (Function.uncurry ψ) y (1, 0)) y.1 ∧
        HasDerivAt (ψ y.1) (fderiv ℝ (Function.uncurry ψ) y (0, 1)) y.2 := by
  filter_upwards [hψ.eventually (by simp)] with ⟨r, z⟩ hy
  have hd := (hy.differentiableAt two_ne_zero).hasFDerivAt
  exact ⟨hd.comp_hasDerivAt (f := fun r => (r, z)) r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r z)),
    hd.comp_hasDerivAt (f := fun z => (r, z)) z ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z))⟩

/-- The second partial derivatives of a function of two variables in terms of its second
derivative. -/
private lemma deriv_deriv_eq_fderiv {ψ : ℝ → ℝ → ℝ} {R Z : ℝ}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (R, Z)) :
    deriv (fun r => deriv (fun r => ψ r Z) r) R =
        fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (R, Z) (1, 0) (1, 0) ∧
      deriv (fun r => deriv (ψ r) Z) R =
        fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (R, Z) (1, 0) (0, 1) ∧
      deriv (deriv (ψ R)) Z =
        fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (R, Z) (0, 1) (0, 1) := by
  have hDd : HasFDerivAt (fderiv ℝ (Function.uncurry ψ)) _ (R, Z) :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ => (r, Z)) ((1 : ℝ), (0 : ℝ)) R :=
    (hasDerivAt_id' R).prodMk (hasDerivAt_const R Z)
  have h2 : HasDerivAt (fun z : ℝ => (R, z)) ((0 : ℝ), (1 : ℝ)) Z :=
    (hasDerivAt_const Z R).prodMk (hasDerivAt_id' Z)
  have k1 (w : ℝ × ℝ) : HasDerivAt (fun r : ℝ => fderiv ℝ (Function.uncurry ψ) (r, Z) w)
      (fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (R, Z) (1, 0) w) R :=
    ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt).comp_hasDerivAt R (hDd.comp_hasDerivAt R h1)
  have k2 (w : ℝ × ℝ) : HasDerivAt (fun z : ℝ => fderiv ℝ (Function.uncurry ψ) (R, z) w)
      (fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (R, Z) (0, 1) w) Z :=
    ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt).comp_hasDerivAt Z (hDd.comp_hasDerivAt Z h2)
  have hev := eventually_hasDerivAt hψ
  have e1 := h1.continuousAt.eventually hev
  have e2 := h2.continuousAt.eventually hev
  refine ⟨?_, ?_, ?_⟩
  · rw [Filter.EventuallyEq.deriv_eq (e1.mono fun r hr => hr.1.deriv)]
    exact (k1 (1, 0)).deriv
  · rw [Filter.EventuallyEq.deriv_eq (e1.mono fun r hr => hr.2.deriv)]
    exact (k1 (0, 1)).deriv
  · rw [Filter.EventuallyEq.deriv_eq (e2.mono fun z hz => hz.2.deriv)]
    exact (k2 (0, 1)).deriv

/-- A quadratic form in two variables with a negative determinant has a negative value. -/
private lemma exists_quadraticForm_neg {A C E : ℝ} (hdet : A * E - C ^ 2 < 0) :
    ∃ a b : ℝ, a ^ 2 * A + 2 * a * b * C + b ^ 2 * E < 0 := by
  rcases lt_trichotomy A 0 with hA | hA | hA
  · exact ⟨1, 0, by linarith⟩
  · subst hA
    have hC : C ≠ 0 := fun h0 => by rw [h0] at hdet; simp at hdet
    have h3 : (-(E + 1) / (2 * C)) ^ 2 * 0 + 2 * (-(E + 1) / (2 * C)) * 1 * C +
        1 ^ 2 * E = -1 := by
      field_simp
      ring
    exact ⟨-(E + 1) / (2 * C), 1, by rw [h3]; norm_num⟩
  · refine ⟨-C, A, ?_⟩
    nlinarith

/-- An X-point is not a local minimum of the flux function. -/
private lemma not_isLocalMin (h : IsXPoint ψ R Z) :
    ¬IsLocalMin (Function.uncurry ψ) (R, Z) := by
  have hψ := h.contDiffAt
  obtain ⟨s1, s2, s3⟩ := deriv_deriv_eq_fderiv hψ
  obtain ⟨d1, d2⟩ := (eventually_hasDerivAt hψ).self_of_nhds
  have hsymm : fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (R, Z) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (R, Z) (0, 1) (1, 0) :=
    (hψ.isSymmSndFDerivAt (by simp)).eq _ _
  have hdet := h.hessian_neg
  rw [s1, s2, s3] at hdet
  have hcrit : fderiv ℝ (Function.uncurry ψ) (R, Z) = 0 := by
    have hg1 := d1.deriv
    have hg2 := d2.deriv
    rw [h.deriv_radius] at hg1
    rw [h.deriv_height] at hg2
    refine ContinuousLinearMap.ext fun w => ?_
    have e : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [e, map_add, map_smul, map_smul, ← hg1, ← hg2]
    simp
  generalize hD₂ : fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (R, Z) = D₂ at hdet hsymm
  -- A direction in which the second derivative is negative.
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, a ^ 2 * D₂ (1, 0) (1, 0) + 2 * a * b * D₂ (1, 0) (0, 1) +
      b ^ 2 * D₂ (0, 1) (0, 1) < 0 :=
    exists_quadraticForm_neg hdet
  refine not_isLocalMin_of_fderiv_neg hψ hcrit (w := a • (1, 0) + b • (0, 1)) ?_
  rw [hD₂]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [← hsymm]
  linarith

/-- An X-point is neither a local minimum nor a local maximum of the flux function. -/
lemma not_isLocalExtr (h : IsXPoint ψ R Z) :
    ¬IsLocalExtr (Function.uncurry ψ) (R, Z) := by
  intro hext
  rcases hext with hmin | hmax
  · exact h.not_isLocalMin hmin
  · have h1 : IsXPoint (fun r z => -ψ r z) R Z := by
      refine ⟨?_, ?_, ?_, h.contDiffAt.neg⟩
      · simp [h.deriv_radius]
      · simp [h.deriv_height]
      · have h2 := h.hessian_neg
        have e1 : _root_.deriv (fun z => -ψ R z) = fun z => -_root_.deriv (ψ R) z :=
          funext fun z => _root_.deriv.fun_neg
        rw [e1]
        simp only [_root_.deriv.fun_neg]
        linarith
    exact h1.not_isLocalMin hmax.neg

end IsXPoint

/-!

## C. The X-points of a Solov'ev solution

-/

/-- The Solov'ev flux function has X-points at `8 c₅ R² = c₂` and
`8 c₅ Z² = c₁ R² / 2 + 2 c₄ + 4 c₅ R²`, above and below the plane `Z = 0`. -/
lemma solovev_isXPoint {c₁ c₂ c₃ c₄ c₅ R Z : ℝ} (hc : c₅ ≠ 0) (hR : R ≠ 0) (hZ : Z ≠ 0)
    (h₁ : 8 * c₅ * R ^ 2 = c₂) (h₂ : 8 * c₅ * Z ^ 2 = c₁ * R ^ 2 / 2 + 2 * c₄ + 4 * c₅ * R ^ 2) :
    IsXPoint (solovevFlux c₁ c₂ c₃ c₄ c₅) R Z := by
  have d1 (r : ℝ) : deriv (fun r => solovevFlux c₁ c₂ c₃ c₄ c₅ r Z) r =
      c₁ * r ^ 3 / 2 + 2 * c₄ * r + c₅ * (4 * r ^ 3 - 8 * r * Z ^ 2) := by
    refine HasDerivAt.deriv ?_
    have h2 := hasDerivAt_pow 2 r
    have h4 := hasDerivAt_pow 4 r
    refine (((((h4.const_mul c₁).div_const 8).add_const (c₂ * Z ^ 2 / 2)).add_const c₃).fun_add
      (h2.const_mul c₄) |>.fun_add ((h4.fun_sub ((h2.const_mul 4).mul_const (Z ^ 2))).const_mul
        c₅)).congr_deriv ?_
    push_cast
    ring
  have d2 (r z : ℝ) : deriv (solovevFlux c₁ c₂ c₃ c₄ c₅ r) z = (c₂ - 8 * c₅ * r ^ 2) * z := by
    refine HasDerivAt.deriv ?_
    have h2 := hasDerivAt_pow 2 z
    refine ((((h2.const_mul c₂).div_const 2).const_add (c₁ * r ^ 4 / 8)).add_const c₃
      |>.add_const (c₄ * r ^ 2) |>.fun_add
        (((h2.const_mul (4 * r ^ 2)).const_sub (r ^ 4)).const_mul c₅)).congr_deriv ?_
    push_cast
    ring
  refine ⟨?_, ?_, ?_, by unfold solovevFlux Function.uncurry; fun_prop⟩
  · rw [d1]
    linear_combination (-R) * h₂
  · rw [d2]
    linear_combination (-Z) * h₁
  · have d3 : deriv (deriv (solovevFlux c₁ c₂ c₃ c₄ c₅ R)) Z = 0 := by
      rw [funext (d2 R)]
      have h3 : c₂ - 8 * c₅ * R ^ 2 = 0 := by linarith
      simp [h3]
    have d4 : deriv (fun r => deriv (solovevFlux c₁ c₂ c₃ c₄ c₅ r) Z) R = -(16 * c₅ * R * Z) := by
      simp only [d2]
      refine HasDerivAt.deriv ?_
      refine ((((hasDerivAt_pow 2 R).const_mul (8 * c₅)).const_sub c₂).mul_const Z).congr_deriv ?_
      push_cast
      ring
    rw [d3, d4, mul_zero, zero_sub, neg_lt_zero, neg_sq]
    positivity

end Plasma
