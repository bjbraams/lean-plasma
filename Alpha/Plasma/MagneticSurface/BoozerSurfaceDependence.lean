/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.MagneticSurface.BoozerCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!

# The dependence of the Boozer angles on the surface label

The Boozer angles are differentiable across the magnetic surfaces.

## i. Overview

The angle shift that leads to the Boozer angles is constructed on each magnetic surface separately.
Coordinates in space need a shift that is differentiable in the surface label also. This module
shows that the currents `I` and `G`, the covariant potential `h` and the shift `ν = h / (G + ι I)`
have as many continuous derivatives in the label and the angles as the covariant components of the
field and the rotational transform. Rational surfaces play no role, because `h` follows from its
gradient in the surface by integration. This is in contrast with the angles of Hamada, which need
the solution of a magnetic differential equation.

The surfaces are labelled by a real number `x` without bounds. The labels of an open interval are
brought into this form by a change of the label.

## ii. Key results

- `Plasma.exists_contDiff_covariant_potential` : The smooth dependence of `I`, `G` and `h`.
- `Plasma.exists_contDiff_boozer_shift` : The smooth shift to the Boozer angles.

## iii. Table of contents

- A. The covariant potential
- B. The shift of the angles

## iv. References

* A. H. Boozer, Plasma equilibrium with rational magnetic surfaces. [ref: boozer_1981]
* W. D. D'haeseleer, W. N. G. Hitchon, J. D. Callen and J. L. Shohet, Flux Coordinates and Magnetic
  Field Structure. [ref: dhaeseleer_etal_1991]
-/

@[expose] public section

namespace Plasma

/-!

## A. The covariant potential

-/

/-- An integral with a variable upper limit depends on the limit and the parameter with the
regularity of the integrand. -/
private lemma contDiff_integral_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ∞}
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ N f) {u : E → ℝ} (hu : ContDiff ℝ N u) :
    ContDiff ℝ N fun p => ∫ s in (0 : ℝ)..u p, f (p, s) := by
  have h1 (p : E) : ∫ s in (0 : ℝ)..u p, f (p, s) =
      u p * ∫ t in (0 : ℝ)..1, f (p, u p * t) := by
    rw [intervalIntegral.mul_integral_comp_mul_left (f := fun s => f (p, s)), mul_zero, mul_one]
  simp only [h1]
  refine hu.mul (ContDiff.parametric_intervalIntegral
    (f := fun q : E × ℝ => f (q.1, u q.1 * q.2)) ?_)
  exact hf.comp (contDiff_fst.prodMk ((hu.comp contDiff_fst).mul contDiff_snd))

/-- If `f - c` has a periodic antiderivative then `c` is the average of `f` over a period. -/
private lemma eq_average_of_hasDerivAt {f g : ℝ → ℝ} {c L : ℝ} (hL : L ≠ 0) (hf : Continuous f)
    (hg : ∀ s, HasDerivAt g (f s - c) s) (hper : g L = g 0) :
    c = L⁻¹ * ∫ s in (0 : ℝ)..L, f s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
    ((hf.sub continuous_const).intervalIntegrable 0 L)
  rw [hper, sub_self, intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, sub_eq_zero] at h
  rw [h, inv_mul_cancel_left₀ hL]

/-- If the constants `I` and `G` have the regularity of the covariant components on all surfaces
then so has the potential `h` that vanishes where both angles are zero. -/
private lemma contDiff_sub_of_hasDerivAt {N : ℕ∞} {bθ bζ h : ℝ → ℝ → ℝ → ℝ} {I G : ℝ → ℝ}
    (h₁ : ContDiff ℝ N fun p : ℝ × ℝ × ℝ => bθ p.1 p.2.1 p.2.2)
    (h₂ : ContDiff ℝ N fun p : ℝ × ℝ × ℝ => bζ p.1 p.2.1 p.2.2)
    (hIs : ContDiff ℝ N I) (hGs : ContDiff ℝ N G)
    (hdθ : ∀ x θ ζ, HasDerivAt (fun θ => h x θ ζ) (bθ x θ ζ - I x) θ)
    (hdζ : ∀ x θ ζ, HasDerivAt (h x θ) (bζ x θ ζ - G x) ζ) :
    ContDiff ℝ N fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2 - h p.1 0 0 := by
  have c₁ (x ζ : ℝ) : Continuous fun s => bθ x s ζ :=
    h₁.continuous.comp (by fun_prop : Continuous fun s : ℝ => (x, s, ζ))
  have c₂ (x θ : ℝ) : Continuous (bζ x θ) :=
    h₂.continuous.comp (by fun_prop : Continuous fun s : ℝ => (x, θ, s))
  have eθ (x θ ζ : ℝ) : ∫ s in (0 : ℝ)..θ, (bθ x s ζ - I x) = h x θ ζ - h x 0 ζ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdθ x s ζ)
      (((c₁ x ζ).sub continuous_const).intervalIntegrable _ _)
  have eζ (x ζ : ℝ) : ∫ s in (0 : ℝ)..ζ, (bζ x 0 s - G x) = h x 0 ζ - h x 0 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdζ x 0 s)
      (((c₂ x 0).sub continuous_const).intervalIntegrable _ _)
  have hval (p : ℝ × ℝ × ℝ) : h p.1 p.2.1 p.2.2 - h p.1 0 0 =
      (∫ s in (0 : ℝ)..p.2.1, (bθ p.1 s p.2.2 - I p.1)) +
        ∫ s in (0 : ℝ)..p.2.2, (bζ p.1 0 s - G p.1) := by
    rw [eθ, eζ]
    ring
  simp only [hval]
  have hx : ContDiff ℝ N fun q : (ℝ × ℝ × ℝ) × ℝ => q.1.1 := contDiff_fst.comp contDiff_fst
  refine ContDiff.add ?_ ?_
  · refine contDiff_integral_upper
      (f := fun q : (ℝ × ℝ × ℝ) × ℝ => bθ q.1.1 q.2 q.1.2.2 - I q.1.1) (ContDiff.sub ?_ ?_)
      (contDiff_fst.comp contDiff_snd)
    · exact h₁.comp (hx.prodMk (contDiff_snd.prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))
    · exact hIs.comp hx
  · refine contDiff_integral_upper
      (f := fun q : (ℝ × ℝ × ℝ) × ℝ => bζ q.1.1 0 q.2 - G q.1.1) (ContDiff.sub ?_ ?_)
      (contDiff_snd.comp contDiff_snd)
    · exact h₂.comp (hx.prodMk (contDiff_const.prodMk contDiff_snd))
    · exact hGs.comp hx

/-- The constants and the covariant potential on each surface have the regularity of the covariant
components `bθ` and `bζ` of the field. The first argument is the label of the surface. -/
lemma exists_contDiff_covariant_potential {N : ℕ∞} (hN : 1 ≤ N) {bθ bζ : ℝ → ℝ → ℝ → ℝ}
    (h₁ : ContDiff ℝ N fun p : ℝ × ℝ × ℝ => bθ p.1 p.2.1 p.2.2)
    (h₂ : ContDiff ℝ N fun p : ℝ × ℝ × ℝ => bζ p.1 p.2.1 p.2.2)
    (h₁θ : ∀ x θ ζ, bθ x (θ + 2 * Real.pi) ζ = bθ x θ ζ)
    (h₁ζ : ∀ x θ ζ, bθ x θ (ζ + 2 * Real.pi) = bθ x θ ζ)
    (h₂θ : ∀ x θ ζ, bζ x (θ + 2 * Real.pi) ζ = bζ x θ ζ)
    (h₂ζ : ∀ x θ ζ, bζ x θ (ζ + 2 * Real.pi) = bζ x θ ζ)
    (hcurl : ∀ x θ ζ, deriv (bθ x θ) ζ = deriv (fun θ => bζ x θ ζ) θ) :
    ∃ (I G : ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ), ContDiff ℝ N I ∧ ContDiff ℝ N G ∧
      ContDiff ℝ N (fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) ∧
      (∀ x θ ζ, h x (θ + 2 * Real.pi) ζ = h x θ ζ) ∧
      (∀ x θ ζ, h x θ (ζ + 2 * Real.pi) = h x θ ζ) ∧
      (∀ x θ ζ, HasDerivAt (fun θ => h x θ ζ) (bθ x θ ζ - I x) θ) ∧
      ∀ x θ ζ, HasDerivAt (h x θ) (bζ x θ ζ - G x) ζ := by
  have hN' : (1 : WithTop ℕ∞) ≤ N := by exact_mod_cast hN
  have hπ := Real.two_pi_pos.ne'
  have hs (x : ℝ) : ContDiff ℝ 1 fun p : ℝ × ℝ => (x, p) := contDiff_const.prodMk contDiff_id
  have hex (x : ℝ) := exists_covariant_potential (bθ := bθ x) (bζ := bζ x)
    ((h₁.of_le hN').comp (hs x)) ((h₂.of_le hN').comp (hs x)) (h₁θ x) (h₁ζ x) (h₂θ x) (h₂ζ x)
    (hcurl x)
  choose I G h hpθ hpζ hdθ hdζ using hex
  -- continuity on the lines used for the integration
  have c₁ (x ζ : ℝ) : Continuous fun s => bθ x s ζ :=
    h₁.continuous.comp (by fun_prop : Continuous fun s : ℝ => (x, s, ζ))
  have c₂ (x θ : ℝ) : Continuous (bζ x θ) :=
    h₂.continuous.comp (by fun_prop : Continuous fun s : ℝ => (x, θ, s))
  have hI (x : ℝ) := eq_average_of_hasDerivAt hπ (c₁ x 0) (fun s => hdθ x s 0)
    (by simpa using hpθ x 0 0)
  have hG (x : ℝ) := eq_average_of_hasDerivAt hπ (c₂ x 0) (hdζ x 0) (by simpa using hpζ x 0 0)
  have hIs : ContDiff ℝ N I := by
    rw [funext hI]
    exact contDiff_const.mul (ContDiff.parametric_intervalIntegral
      (f := fun q : ℝ × ℝ => bθ q.1 q.2 0)
      (h₁.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))))
  have hGs : ContDiff ℝ N G := by
    rw [funext hG]
    exact contDiff_const.mul (ContDiff.parametric_intervalIntegral
      (f := fun q : ℝ × ℝ => bζ q.1 0 q.2)
      (h₂.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))))
  refine ⟨I, G, fun x θ ζ => h x θ ζ - h x 0 0, hIs, hGs,
    contDiff_sub_of_hasDerivAt h₁ h₂ hIs hGs hdθ hdζ, fun x θ ζ => by simp only [hpθ],
    fun x θ ζ => by simp only [hpζ], fun x θ ζ => (hdθ x θ ζ).sub_const _,
    fun x θ ζ => (hdζ x θ ζ).sub_const _⟩

/-!

## B. The shift of the angles

-/

/-- **Boozer angles in space.** If no current flows through the surfaces and `G + ι I` does not
vanish then there is one shift `ν` for all surfaces, with the regularity of the field and of the
rotational transform `ι`. Its derivatives in the angles satisfy the assumptions of
`Plasma.boozer_form`. -/
lemma exists_contDiff_boozer_shift {N : ℕ∞} (hN : 1 ≤ N) {ι : ℝ → ℝ} (hι : ContDiff ℝ N ι)
    {bθ bζ : ℝ → ℝ → ℝ → ℝ}
    (h₁ : ContDiff ℝ N fun p : ℝ × ℝ × ℝ => bθ p.1 p.2.1 p.2.2)
    (h₂ : ContDiff ℝ N fun p : ℝ × ℝ × ℝ => bζ p.1 p.2.1 p.2.2)
    (h₁θ : ∀ x θ ζ, bθ x (θ + 2 * Real.pi) ζ = bθ x θ ζ)
    (h₁ζ : ∀ x θ ζ, bθ x θ (ζ + 2 * Real.pi) = bθ x θ ζ)
    (h₂θ : ∀ x θ ζ, bζ x (θ + 2 * Real.pi) ζ = bζ x θ ζ)
    (h₂ζ : ∀ x θ ζ, bζ x θ (ζ + 2 * Real.pi) = bζ x θ ζ)
    (hcurl : ∀ x θ ζ, deriv (bθ x θ) ζ = deriv (fun θ => bζ x θ ζ) θ)
    (hne : ∀ x θ ζ, 0 < bζ x θ ζ + ι x * bθ x θ ζ) :
    ∃ (I G : ℝ → ℝ) (ν : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ N I ∧ ContDiff ℝ N G ∧ ContDiff ℝ N ν ∧
      (∀ x, 0 < G x + ι x * I x) ∧
      (∀ x θ ζ, ν (x, θ + 2 * Real.pi, ζ) = ν (x, θ, ζ)) ∧
      (∀ x θ ζ, ν (x, θ, ζ + 2 * Real.pi) = ν (x, θ, ζ)) ∧
      (∀ x θ ζ, (G x + ι x * I x) * fderiv ℝ ν (x, θ, ζ) (0, 1, 0) = bθ x θ ζ - I x) ∧
      ∀ x θ ζ, (G x + ι x * I x) * fderiv ℝ ν (x, θ, ζ) (0, 0, 1) = bζ x θ ζ - G x := by
  have hN' : (1 : WithTop ℕ∞) ≤ N := by exact_mod_cast hN
  obtain ⟨I, G, h, hI, hG, hh, hpθ, hpζ, hdθ, hdζ⟩ :=
    exists_contDiff_covariant_potential hN h₁ h₂ h₁θ h₁ζ h₂θ h₂ζ hcurl
  -- the potential has a point where its derivative along the field is zero
  have hpos (x : ℝ) : 0 < G x + ι x * I x := by
    have hc : Continuous fun p : ℝ × ℝ => h x p.1 p.2 :=
      hh.continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (x, p.1, p.2))
    obtain ⟨p, -, hp⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_isMaxOn
        ⟨(0, 0), ⟨⟨le_rfl, Real.two_pi_pos.le⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩⟩ hc.continuousOn
    have hmax (θ ζ : ℝ) : h x θ ζ ≤ h x p.1 p.2 := by
      obtain ⟨a, ha, ha'⟩ := (show Function.Periodic (fun θ => h x θ ζ) (2 * Real.pi) from
        fun θ => hpθ x θ ζ).exists_mem_Ico₀ Real.two_pi_pos θ
      obtain ⟨b, hb, hb'⟩ := (show Function.Periodic (h x a) (2 * Real.pi) from
        hpζ x a).exists_mem_Ico₀ Real.two_pi_pos ζ
      rw [ha', hb']
      exact hp (show (a, b) ∈ _ from ⟨Set.Ico_subset_Icc_self ha, Set.Ico_subset_Icc_self hb⟩)
    have e1 : bθ x p.1 p.2 - I x = 0 :=
      IsLocalMax.hasDerivAt_eq_zero (.of_forall fun θ => hmax θ p.2) (hdθ x p.1 p.2)
    have e2 : bζ x p.1 p.2 - G x = 0 :=
      IsLocalMax.hasDerivAt_eq_zero (.of_forall fun ζ => hmax p.1 ζ) (hdζ x p.1 p.2)
    have e3 := hne x p.1 p.2
    rwa [sub_eq_zero.mp e1, sub_eq_zero.mp e2] at e3
  set ν : ℝ × ℝ × ℝ → ℝ := fun p => h p.1 p.2.1 p.2.2 / (G p.1 + ι p.1 * I p.1) with hν
  have hνs : ContDiff ℝ N ν := hh.div ((hG.comp contDiff_fst).add
    ((hι.comp contDiff_fst).mul (hI.comp contDiff_fst))) fun p => (hpos p.1).ne'
  have hd (p : ℝ × ℝ × ℝ) : HasFDerivAt ν (fderiv ℝ ν p) p :=
    (hνs.differentiable (by exact_mod_cast (zero_lt_one.trans_le hN).ne') p).hasFDerivAt
  refine ⟨I, G, ν, hI, hG, hνs, hpos, fun x θ ζ => by simp only [hν, hpθ],
    fun x θ ζ => by simp only [hν, hpζ], fun x θ ζ => ?_, fun x θ ζ => ?_⟩
  · have h3 : HasDerivAt (fun θ => ν (x, θ, ζ)) (fderiv ℝ ν (x, θ, ζ) (0, 1, 0)) θ := by
      have h4 : HasDerivAt (fun θ : ℝ => (x, θ, ζ)) (0, 1, 0) θ :=
        (hasDerivAt_const θ x).prodMk ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ ζ))
      exact HasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => (x, θ, ζ)) θ (hd _) h4
    have h5 : HasDerivAt (fun θ => ν (x, θ, ζ)) ((bθ x θ ζ - I x) / (G x + ι x * I x)) θ :=
      (hdθ x θ ζ).div_const (G x + ι x * I x)
    rw [h3.unique h5, mul_div_cancel₀ _ (hpos x).ne']
  · have h3 : HasDerivAt (fun ζ => ν (x, θ, ζ)) (fderiv ℝ ν (x, θ, ζ) (0, 0, 1)) ζ := by
      have h4 : HasDerivAt (fun ζ : ℝ => (x, θ, ζ)) (0, 0, 1) ζ :=
        (hasDerivAt_const ζ x).prodMk ((hasDerivAt_const ζ θ).prodMk (hasDerivAt_id' ζ))
      exact HasFDerivAt.comp_hasDerivAt (f := fun ζ : ℝ => (x, θ, ζ)) ζ (hd _) h4
    have h5 : HasDerivAt (fun ζ => ν (x, θ, ζ)) ((bζ x θ ζ - G x) / (G x + ι x * I x)) ζ :=
      (hdζ x θ ζ).div_const (G x + ι x * I x)
    rw [h3.unique h5, mul_div_cancel₀ _ (hpos x).ne']

end Plasma
