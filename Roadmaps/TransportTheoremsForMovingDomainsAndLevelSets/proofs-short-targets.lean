import Mathlib
import TauCeti.Analysis.Calculus.FDeriv.Adjugate

/-!
# Transport theorems for moving domains and level sets: suggested statements

The roadmap is `README.md`, and it is definitive. This file gives suggested Lean forms of the
statements that carry a Lean name there. It is not an exhaustive checklist: the other statements
of the README are targets as well. The one declaration with a proof is the form of Tau Ceti's
identity that §1.1 uses.
-/

set_option autoImplicit false
open scoped Matrix
namespace Matrix
variable {ι E 𝕜 : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem differentiableAt_mulVec {κ : Type*} [Finite κ]
    {M : E → Matrix κ ι 𝕜} {v : E → ι → 𝕜} {x : E}
    (hM : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ M y i j) x) (hv : DifferentiableAt 𝕜 v x) :
    DifferentiableAt 𝕜 (fun y ↦ M y *ᵥ v y) x := by sorry
theorem sum_fderiv_mulVec_eq_trace_of_sum_fderiv_eq_zero
    (A : E → Matrix ι ι 𝕜) (v : E → ι → 𝕜) (e : ι → E) (x : E)
    (hA : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ A y i j) x)
    (hv : ∀ j, DifferentiableAt 𝕜 (fun y ↦ v y j) x)
    (hdiv : ∀ j, ∑ i, fderiv 𝕜 (fun y ↦ A y i j) x (e i) = 0) :
    ∑ i, fderiv 𝕜 (fun y ↦ (A y *ᵥ v y) i) x (e i) =
      (A x * Matrix.of (fun j i ↦ fderiv 𝕜 (fun y ↦ v y j) x (e i))).trace := by sorry
end Matrix
noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace TauCetiRoadmap.TransportTheoremsForMovingDomainsAndLevelSets

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The Jacobian matrix, with the entry `∂ⱼ Xᵢ` in row `i` and column `j`. -/
def jacobian (X : (ι → ℝ) → ι → ℝ) (z : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ X z (Pi.single j 1) i

/-- The divergence of a vector field. -/
def dv (a : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, fderiv ℝ a x (Pi.single i 1) i

/-- The density of the flux of the vector `v` through the hypersurface `X` in `ℝⁿ⁺¹`: the
determinant with the rows `v, ∂₁X, …, ∂ₙX`. -/
def fluxDensity (X : (Fin n → ℝ) → Fin (n + 1) → ℝ) (z : Fin n → ℝ) (v : Fin (n + 1) → ℝ) : ℝ :=
  Matrix.det (Matrix.of (Fin.cons v fun i ↦ fderiv ℝ X z (Pi.single i 1)))

/-- The function has the period one in each variable. -/
def IsPeriodic {F : Type*} (X : (Fin n → ℝ) → F) : Prop :=
  ∀ z i, X (z + Pi.single i 1) = X z

/-- The closed unit cube. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := Icc 0 1

/-! ## Layer 1: cofactors and moving coordinates -/

/-- §1.1. Piola's identity for the derivative of a map, from Tau Ceti. -/
theorem sum_fderiv_adjugate_jacobian {X : (ι → ℝ) → ι → ℝ} {z : ι → ℝ}
    (hX : ContDiffAt ℝ 2 X z) (i : ι) :
    ∑ j, fderiv ℝ (fun y ↦ (jacobian X y).adjugate j i) z (Pi.single j 1) = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ X) z :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hA (k l : ι) : HasFDerivAt (fun y ↦ fderiv ℝ X y (Pi.single k 1) l)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) l).comp
        (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single k (1 : ℝ)))).comp
          (fderiv ℝ (fderiv ℝ X) z)) z := by
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) l).comp
      (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single k (1 : ℝ)))).hasFDerivAt.comp z
        hd.hasFDerivAt
    exact this
  have hs := hX.isSymmSndFDerivAt (by simp)
  have h := Matrix.sum_fderiv_adjugate_eq_zero_of_comm (fun y ↦ (jacobian X y).transpose)
    (fun j ↦ Pi.single j (1 : ℝ)) z (fun k l ↦ (hA k l).differentiableAt)
    (fun j k l ↦ by
      change fderiv ℝ (fun y ↦ fderiv ℝ X y (Pi.single k 1) l) z _ =
        fderiv ℝ (fun y ↦ fderiv ℝ X y (Pi.single j 1) l) z _
      rw [(hA k l).fderiv, (hA j l).fderiv]
      exact congrFun (hs.eq (Pi.single j 1) (Pi.single k 1)) l) i
  simpa only [← Matrix.adjugate_transpose, Matrix.transpose_apply] using h

/-- §1.1. The Piola transform. -/
theorem dv_adjugate_mulVec {X a : (ι → ℝ) → ι → ℝ} {z : ι → ℝ} (hX : ContDiffAt ℝ 2 X z)
    (ha : DifferentiableAt ℝ a (X z)) :
    dv (fun z ↦ (jacobian X z).adjugate *ᵥ a (X z)) z = (jacobian X z).det * dv a (X z) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ X) z :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hXd : DifferentiableAt ℝ X z := hX.differentiableAt two_ne_zero
  have hJ (k l : ι) : DifferentiableAt ℝ (fun y ↦ jacobian X y k l) z := by
    simp only [jacobian, Matrix.of_apply]
    exact differentiableAt_pi.1 (hd.clm_apply (differentiableAt_const _)) k
  have hA (i j : ι) : DifferentiableAt ℝ (fun y ↦ (jacobian X y).adjugate i j) z :=
    Matrix.differentiableAt_adjugate_apply _ _ hJ i j
  have haX : DifferentiableAt ℝ (fun z ↦ a (X z)) z := ha.comp z hXd
  have key := Matrix.sum_fderiv_mulVec_eq_trace_of_sum_fderiv_eq_zero
    (fun y ↦ (jacobian X y).adjugate) (fun y ↦ a (X y)) (fun j ↦ Pi.single j (1 : ℝ)) z hA
    (differentiableAt_pi.1 haX) (sum_fderiv_adjugate_jacobian hX)
  have hM : DifferentiableAt ℝ (fun z ↦ (jacobian X z).adjugate *ᵥ a (X z)) z :=
    Matrix.differentiableAt_mulVec hA haX
  have hc : (Matrix.of fun j i ↦ fderiv ℝ (fun y ↦ a (X y) j) z (Pi.single i 1)) =
      jacobian a (X z) * jacobian X z := by
    ext j i
    have h1 : fderiv ℝ (fun y ↦ a (X y) j) z = (ContinuousLinearMap.proj j).comp
        ((fderiv ℝ a (X z)).comp (fderiv ℝ X z)) := by
      rw [fderiv_apply haX, ← fderiv_comp z ha hXd]; rfl
    simp only [Matrix.of_apply, h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Matrix.mul_apply, jacobian]
    conv_lhs => rw [pi_eq_sum_univ' (fderiv ℝ X z (Pi.single i 1))]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm]
  rw [hc] at key
  calc dv (fun z ↦ (jacobian X z).adjugate *ᵥ a (X z)) z
      = ∑ i, fderiv ℝ (fun y ↦ ((jacobian X y).adjugate *ᵥ a (X y)) i) z (Pi.single i 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fderiv_apply hM]; rfl
    _ = _ := key
    _ = (jacobian X z).det * dv a (X z) := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
          Matrix.mul_one, Matrix.trace_smul]
        rfl

/-- 3.3 -/
theorem fluxDensity_comp_eq {Y : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {Z : (Fin n → ℝ) → Fin (n + 1) → ℝ} {y : Fin n → ℝ} (hY : DifferentiableAt ℝ Y (Z y))
    (hZ : DifferentiableAt ℝ Z y) (hdet : (jacobian Y (Z y)).det ≠ 0) {v v' : Fin (n + 1) → ℝ}
    (hv : (jacobian Y (Z y)).det • v' = jacobian Y (Z y) *ᵥ v) :
    fluxDensity (Y ∘ Z) y v' = fluxDensity Z y v := by
  have h : ∀ i, fderiv ℝ (Y ∘ Z) y (Pi.single i 1) =
      jacobian Y (Z y) *ᵥ fderiv ℝ Z y (Pi.single i 1) := fun i ↦ by
    rw [fderiv_comp y hY hZ, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [pi_eq_sum_univ' (fderiv ℝ Z y (Pi.single i 1))]
    ext j
    simp [jacobian, Matrix.mulVec, dotProduct, map_sum, mul_comm]
  have hrow : (Matrix.of (Fin.cons ((jacobian Y (Z y)).det • v')
      fun i ↦ fderiv ℝ (Y ∘ Z) y (Pi.single i 1)) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) =
      Matrix.of (Fin.cons v fun i ↦ fderiv ℝ Z y (Pi.single i 1)) *
        (jacobian Y (Z y)).transpose := by
    ext i j
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [hv, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    · simp [h, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hd := congrArg Matrix.det hrow
  rw [Matrix.det_mul, Matrix.det_transpose] at hd
  have hs : (Matrix.of (Fin.cons ((jacobian Y (Z y)).det • v')
      fun i ↦ fderiv ℝ (Y ∘ Z) y (Pi.single i 1)) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ).det =
      (jacobian Y (Z y)).det * fluxDensity (Y ∘ Z) y v' := by
    have := Matrix.det_updateRow_smul (Matrix.of (Fin.cons v'
      fun i ↦ fderiv ℝ (Y ∘ Z) y (Pi.single i 1)) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) 0
      (jacobian Y (Z y)).det v'
    have e (w : Fin (n+1) → ℝ) : (Matrix.of (Fin.cons v'
      fun i ↦ fderiv ℝ (Y ∘ Z) y (Pi.single i 1)) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ).updateRow 0 w
      = Matrix.of (Fin.cons w fun i ↦ fderiv ℝ (Y ∘ Z) y (Pi.single i 1)) := by
      ext i j; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [Matrix.updateRow_apply]
    rw [e, e] at this
    exact this
  rw [hs, mul_comm] at hd
  exact mul_right_cancel₀ hdet hd
end TauCetiRoadmap.TransportTheoremsForMovingDomainsAndLevelSets
