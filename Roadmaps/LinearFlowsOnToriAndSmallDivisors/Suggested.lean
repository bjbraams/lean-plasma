import Mathlib

/-!
# Suggested statements: linear flows on tori and small divisors

`README.md` is the roadmap. This file records possible Lean forms of its headline statements, to
show that they can be stated over Mathlib. Names and forms are suggestions. Definitions marked as
copied agree with declarations of Tau Ceti.
-/

noncomputable section

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped Real ContDiff ENNReal

namespace TauCetiRoadmap.LinearFlowsOnToriAndSmallDivisors

variable {d : Type*} [Fintype d]

/-- The point of the torus with the coordinates `x`. -/
def toTorus (x : d → ℝ) : UnitAddTorus d := fun i ↦ (x i : UnitAddCircle)

/-- The linear flow, the value of Tau Ceti `TauCeti.linearTorusFlow w t z`. -/
def torusFlow (w : d → ℝ) (t : ℝ) (z : UnitAddTorus d) : UnitAddTorus d :=
  z + fun i ↦ ((t * w i : ℝ) : UnitAddCircle)

/-- The divisor `n · w`. -/
def divisor (w : d → ℝ) (n : d → ℤ) : ℝ := ∑ i, (n i : ℝ) * w i

/-- The function `f` has the derivative `g` along the linear flow. -/
def IsFlowSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : d → ℝ)
    (f g : UnitAddTorus d → E) : Prop :=
  ∀ z, HasDerivAt (fun t : ℝ ↦ f (torusFlow w t z)) (g z) 0

/-- The vector `w` is Diophantine with the constant `c` and the exponent `τ`. -/
def IsDiophantine (c τ : ℝ) (w : d → ℝ) : Prop :=
  ∀ n : d → ℤ, n ≠ 0 → c * ‖n‖ ^ (-τ) ≤ |divisor w n|

/-- The translation by `α` is Diophantine with the constant `c` and the exponent `τ`. -/
def IsDiophantineMod (c τ : ℝ) (α : d → ℝ) : Prop :=
  ∀ n : d → ℤ, n ≠ 0 → ∀ k : ℤ, c * ‖n‖ ^ (-τ) ≤ |divisor α n - k|

/-- The trigonometric polynomial with the coefficients `c`. -/
def trigPoly (c : (d → ℤ) →₀ ℂ) (z : UnitAddTorus d) : ℂ := c.sum fun n a ↦ a * mFourier n z

/-- The strip `|Im zᵢ| < r`. -/
def strip (d : Type*) (r : ℝ) : Set (d → ℂ) := {z | ∀ i, |(z i).im| < r}

/-! ## Layer 1: resonances and time averages -/

/-- §1.1 -/
theorem exists_trigPoly_isFlowSolution_iff (w : d → ℝ) (c : (d → ℤ) →₀ ℂ) :
    (∃ b, IsFlowSolution w (trigPoly b) (trigPoly c)) ↔ ∀ n, divisor w n = 0 → c n = 0 := by
  sorry

/-- §1.1 -/
theorem forall_torusFlow_eq_iff (w : d → ℝ) {f : UnitAddTorus d → ℂ} (hf : Continuous f) :
    (∀ t z, f (torusFlow w t z) = f z) ↔ ∀ n, divisor w n ≠ 0 → mFourierCoeff f n = 0 := by
  sorry

/-- §1.2 -/
theorem exists_tendstoUniformly_timeAverage (w : d → ℝ) (f : C(UnitAddTorus d, ℂ)) :
    ∃ P : C(UnitAddTorus d, ℂ),
      (∀ n, (divisor w n = 0 → mFourierCoeff P n = mFourierCoeff f n) ∧
        (divisor w n ≠ 0 → mFourierCoeff P n = 0)) ∧
      TendstoUniformly (fun (T : ℝ) z ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f (torusFlow w t z)) P atTop := by
  sorry

/-! ## Layer 2: criteria without arithmetic -/

/-- §2.1 -/
theorem exists_continuous_sub_eq_of_bounded {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (φ : X ≃ₜ X) (hφ : ∀ x, DenseRange fun n : ℤ ↦ (φ ^ n) x) {g : X → ℝ}
    (hg : Continuous g) {x₀ : X} {C : ℝ} (hC : ∀ n : ℕ, |∑ i ∈ Finset.range n, g (φ^[i] x₀)| ≤ C) :
    ∃ u : X → ℝ, Continuous u ∧ ∀ x, u (φ x) - u x = g x := by
  sorry

/-- §2.1 -/
theorem exists_continuous_hasDerivAt_of_bounded {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (φ : Flow ℝ X) (hφ : ∀ x, DenseRange fun t ↦ φ t x) {g : X → ℝ}
    (hg : Continuous g) {x₀ : X} {C : ℝ}
    (hC : ∀ t, 0 ≤ t → |∫ s in (0 : ℝ)..t, g (φ s x₀)| ≤ C) :
    ∃ u : X → ℝ, Continuous u ∧ ∀ x, HasDerivAt (fun t ↦ u (φ t x)) (g x) 0 := by
  sorry

/-- §2.2 -/
theorem exists_continuous_hasDerivAt_iff_of_periodic {X : Type*} [TopologicalSpace X]
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (φ : Flow ℝ X) {T : ℝ} (hT : 0 < T)
    (hφ : ∀ x, φ T x = x) {g : X → E} (hg : Continuous g) :
    (∃ u : X → E, Continuous u ∧ ∀ x, HasDerivAt (fun t ↦ u (φ t x)) (g x) 0) ↔
      ∀ x, ∫ s in (0 : ℝ)..T, g (φ s x) = 0 := by
  sorry

/-- §2.2 -/
theorem exists_contDiff_isFlowSolution_iff_of_periodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : d → ℝ} {T : ℝ} (hT : 0 < T)
    {m : d → ℤ} (hm : ∀ i, T * w i = m i) {k : ℕ∞} {g : UnitAddTorus d → E}
    (hg : ContDiff ℝ k fun x : d → ℝ ↦ g (toTorus x)) :
    (∃ f, ContDiff ℝ k (fun x : d → ℝ ↦ f (toTorus x)) ∧ IsFlowSolution w f g) ↔
      ∀ z, ∫ s in (0 : ℝ)..T, g (torusFlow w s z) = 0 := by
  sorry

/-- §2.3 -/
theorem exists_memLp_two_solution_iff (w : d → ℝ) {g : UnitAddTorus d → ℂ}
    (hg : MemLp g 2 volume) :
    (∃ f : UnitAddTorus d → ℂ, MemLp f 2 volume ∧
      Tendsto (fun t : ℝ ↦ eLpNorm (fun z ↦ t⁻¹ • (f (torusFlow w t z) - f z) - g z) 2 volume)
        (𝓝[≠] 0) (𝓝 0)) ↔
      (∀ n, divisor w n = 0 → mFourierCoeff g n = 0) ∧
        Summable fun n ↦ ‖mFourierCoeff g n‖ ^ 2 / divisor w n ^ 2 := by
  sorry

/-! ## Layer 3: Diophantine vectors -/

/-- §3.1 -/
theorem card_sub_one_le_of_isDiophantine (hd : 2 ≤ Fintype.card d) {c τ : ℝ} (hc : 0 < c)
    {w : d → ℝ} (h : IsDiophantine c τ w) : (Fintype.card d : ℝ) - 1 ≤ τ := by
  sorry

/-- §3.1 -/
theorem exists_isDiophantine_iff_not_liouville {ι : ℝ} (hι : Irrational ι) :
    (∃ c > 0, ∃ τ, IsDiophantine c τ ![ι, 1]) ↔ ¬ Liouville ι := by
  sorry

/-- §3.2 -/
theorem ae_exists_isDiophantine {τ : ℝ} (hτ : (Fintype.card d : ℝ) - 1 < τ) :
    ∀ᵐ w : d → ℝ, ∃ c > 0, IsDiophantine c τ w := by
  sorry

/-- §3.2 -/
theorem eventually_residual_not_isDiophantine (hd : 2 ≤ Fintype.card d) :
    ∀ᶠ w : d → ℝ in residual (d → ℝ),
      (∀ n, divisor w n = 0 → n = 0) ∧ ∀ c > 0, ∀ τ, ¬ IsDiophantine c τ w := by
  sorry

/-- §3.3 -/
theorem exists_isDiophantine_of_mem_intermediateField (F : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ F] {w : d → ℝ} (hw : ∀ i, w i ∈ F) (hw' : LinearIndependent ℚ w) :
    ∃ c > 0, IsDiophantine c (Module.finrank ℚ F - 1) w := by
  sorry

/-! ## Layer 4: Diophantine directions -/

/-- §4.1 -/
theorem exists_contDiff_isFlowSolution {c τ : ℝ} (hc : 0 < c) {k K : ℕ}
    (hK : k + τ + (Fintype.card d : ℝ) / 2 < K) (hkK : k < K) :
    ∃ C : ℝ, ∀ w : d → ℝ, IsDiophantine c τ w → ∀ g : UnitAddTorus d → ℂ,
      ContDiff ℝ K (fun x : d → ℝ ↦ g (toTorus x)) → ∫ z, g z = 0 → ∃ f, ContDiff ℝ k (fun x : d → ℝ ↦ f (toTorus x)) ∧ IsFlowSolution w f g ∧
        ∫ z, f z = 0 ∧ ∀ M, (∀ x, ‖iteratedFDeriv ℝ K (fun x : d → ℝ ↦ g (toTorus x)) x‖ ≤ M) →
          ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun x : d → ℝ ↦ f (toTorus x)) x‖ ≤ C * M := by
  sorry

/-- §4.1 -/
theorem exists_smooth_isFlowSolution_iff {c τ : ℝ} (hc : 0 < c) {w : d → ℝ}
    (hw : IsDiophantine c τ w) {g : UnitAddTorus d → ℂ}
    (hg : ContDiff ℝ ∞ fun x : d → ℝ ↦ g (toTorus x)) :
    (∃ f, ContDiff ℝ ∞ (fun x : d → ℝ ↦ f (toTorus x)) ∧ IsFlowSolution w f g) ↔
      ∫ z, g z = 0 := by
  sorry

/-- §4.2 -/
theorem exists_differentiableOn_strip_solution {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, ∀ w : d → ℝ, IsDiophantine c τ w → ∀ ρ δ, 0 < δ → δ < ρ → ∀ (M : ℝ) (G : (d → ℂ) → ℂ),
      DifferentiableOn ℂ G (strip d ρ) → (∀ z ∈ strip d ρ, ‖G z‖ ≤ M) →
      (∀ z ∈ strip d ρ, ∀ m : d → ℤ, G (fun i ↦ z i + m i) = G z) →
      ∫ x in univ.pi fun _ : d ↦ Icc (0 : ℝ) 1, G (fun i ↦ (x i : ℂ)) = 0 →
      ∃ F : (d → ℂ) → ℂ, DifferentiableOn ℂ F (strip d (ρ - δ)) ∧
        (∀ z ∈ strip d (ρ - δ), ∀ m : d → ℤ, F (fun i ↦ z i + m i) = F z) ∧
        (∀ z ∈ strip d (ρ - δ), fderiv ℂ F z (fun i ↦ (w i : ℂ)) = G z) ∧
        ∀ z ∈ strip d (ρ - δ), ‖F z‖ ≤ C * M * δ ^ (-(τ + (Fintype.card d : ℝ) / 2)) := by
  sorry

/-- §4.3 -/
theorem exists_isDiophantine_iff_forall_exists_smooth (w : d → ℝ) :
    (∃ c > 0, ∃ τ, IsDiophantine c τ w) ↔
      ∀ g : UnitAddTorus d → ℂ, ContDiff ℝ ∞ (fun x : d → ℝ ↦ g (toTorus x)) → ∫ z, g z = 0 →
        ∃ f, ContDiff ℝ ∞ (fun x : d → ℝ ↦ f (toTorus x)) ∧ IsFlowSolution w f g := by
  sorry

/-! ## Layer 5: the obstruction for other directions -/

/-- §5.1 -/
theorem exists_smooth_forall_not_bounded {w : d → ℝ} (h0 : ∀ n, divisor w n = 0 → n = 0)
    (hw : ∀ c > 0, ∀ τ, ¬ IsDiophantine c τ w) :
    ∃ g : UnitAddTorus d → ℝ, ContDiff ℝ ∞ (fun x : d → ℝ ↦ g (toTorus x)) ∧ ∫ z, g z = 0 ∧
      (∀ f : UnitAddTorus d → ℂ, Integrable f →
        ∃ n, mFourierCoeff (fun z ↦ (g z : ℂ)) n ≠ 2 * π * I * divisor w n * mFourierCoeff f n) ∧
      ∀ z C, ∃ t > 0, C < |∫ s in (0 : ℝ)..t, g (torusFlow w s z)| := by
  sorry

/-- §5.2 -/
theorem exists_sequence_forall_combination {w : d → ℝ} (h0 : ∀ n, divisor w n = 0 → n = 0)
    (hw : ∀ c > 0, ∀ τ, ¬ IsDiophantine c τ w) :
    ∃ G : ℕ → UnitAddTorus d → ℝ,
      (∀ k, ContDiff ℝ ∞ (fun x : d → ℝ ↦ G k (toTorus x)) ∧ ∫ z, G k z = 0) ∧
      ∀ a : ℕ →₀ ℝ, a ≠ 0 →
        ¬ ∃ f, Continuous f ∧ IsFlowSolution w f fun z ↦ a.sum fun k s ↦ s * G k z := by
  sorry

/-! ## Layer 6: translations and time changes -/

/-- §6.1 -/
theorem exists_isDiophantine_option_iff (α : d → ℝ) :
    (∃ c > 0, ∃ τ, IsDiophantine c τ fun i : Option d ↦ i.elim 1 α) ↔
      ∃ c > 0, ∃ τ, IsDiophantineMod c τ α := by
  sorry

/-- §6.1 -/
theorem exists_smooth_sub_eq_iff {c τ : ℝ} (hc : 0 < c) {α : d → ℝ}
    (hα : IsDiophantineMod c τ α) {g : UnitAddTorus d → ℂ}
    (hg : ContDiff ℝ ∞ fun x : d → ℝ ↦ g (toTorus x)) :
    (∃ f : UnitAddTorus d → ℂ, ContDiff ℝ ∞ (fun x : d → ℝ ↦ f (toTorus x)) ∧
      ∀ z, f (z + toTorus α) - f z = g z) ↔ ∫ z, g z = 0 := by
  sorry

/-- §6.2 -/
theorem exists_smooth_conjugation_of_timeChange {c τ : ℝ} (hc : 0 < c) {w : d → ℝ}
    (hw : IsDiophantine c τ w) {u : UnitAddTorus d → ℝ}
    (hu : ContDiff ℝ ∞ fun x : d → ℝ ↦ u (toTorus x)) (hu0 : ∀ z, 0 < u z) :
    ∃ h : UnitAddTorus d → ℝ, ContDiff ℝ ∞ (fun x : d → ℝ ↦ h (toTorus x)) ∧
      (∀ x, 0 < 1 + fderiv ℝ (fun x : d → ℝ ↦ h (toTorus x)) x w) ∧
      Function.Bijective (fun z ↦ torusFlow w (h z) z) ∧
      ∀ γ : ℝ → d → ℝ, (∀ t, HasDerivAt γ (u (toTorus (γ t)) • w) t) → ∀ t,
        torusFlow w (h (toTorus (γ t))) (toTorus (γ t)) =
          torusFlow w (t * (∫ z, (u z)⁻¹)⁻¹)
            (torusFlow w (h (toTorus (γ 0))) (toTorus (γ 0))) := by
  sorry

/-! ## Layer 7: families of directions -/

/-- §7.1 -/
theorem exists_quotient_bound (j : ℕ) :
    ∃ C : ℝ, ∀ (a b x₀ β Λ Q : ℝ) (l : ℝ → ℝ) (q : ℝ → ℂ), x₀ ∈ Ioo a b → 0 < β →
      ContDiffOn ℝ (j + 1) l (Ioo a b) → ContDiffOn ℝ (j + 1) q (Ioo a b) → l x₀ = 0 → q x₀ = 0 →
      (∀ x ∈ Ioo a b, β ≤ |deriv l x|) →
      (∀ i ≤ j + 1, ∀ x ∈ Ioo a b, |iteratedDeriv i l x| ≤ Λ ∧ ‖iteratedDeriv i q x‖ ≤ Q) →
      ∃ h : ℝ → ℂ, ContDiffOn ℝ j h (Ioo a b) ∧ ∀ x ∈ Ioo a b, q x = l x * h x ∧
        ‖iteratedDeriv j h x‖ ≤ C * Λ ^ j / β ^ (j + 1) * Q := by
  sorry

/-- §7.1 -/
theorem exists_contDiffOn_family_solution {a b : ℝ} {w : ℝ → d → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Ioo a b))
    (hN : ∀ a' b', a < a' → a' < b' → b' < b → ∃ c > 0, ∃ τ : ℝ, ∀ x ∈ Icc a' b',
      ∀ n : d → ℤ, n ≠ 0 → c * ‖n‖ ^ (-τ) ≤ |divisor (w x) n| + |divisor (deriv w x) n|)
    {g : ℝ → UnitAddTorus d → ℂ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × (d → ℝ) ↦ g p.1 (toTorus p.2)) (Ioo a b ×ˢ univ))
    (h0 : ∀ x ∈ Ioo a b, ∀ n, divisor (w x) n = 0 → mFourierCoeff (g x) n = 0) :
    ∃ f : ℝ → UnitAddTorus d → ℂ,
      ContDiffOn ℝ ∞ (fun p : ℝ × (d → ℝ) ↦ f p.1 (toTorus p.2)) (Ioo a b ×ˢ univ) ∧
      ∀ x ∈ Ioo a b, IsFlowSolution (w x) (f x) (g x) ∧ ∫ z, f x z = 0 := by
  sorry

/-- §7.1 -/
theorem exists_contDiffOn_solution_of_deriv_ne_zero {a b : ℝ} {ι : ℝ → ℝ}
    (hι : ContDiffOn ℝ ∞ ι (Ioo a b)) (hι' : ∀ x ∈ Ioo a b, deriv ι x ≠ 0)
    {g : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ g p.1 (toTorus p.2)) (Ioo a b ×ˢ univ)) :
    (∃ f : ℝ → UnitAddTorus (Fin 2) → ℂ,
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ f p.1 (toTorus p.2)) (Ioo a b ×ˢ univ) ∧
      ∀ x ∈ Ioo a b, IsFlowSolution ![ι x, 1] (f x) (g x)) ↔
      ∀ x ∈ Ioo a b, ∀ (p : ℤ) (q : ℕ), 0 < q → ι x = p / q →
        ∀ z, ∫ s in (0 : ℝ)..q, g x (torusFlow ![ι x, 1] s z) = 0 := by
  sorry

/-- §7.2 -/
theorem not_exists_continuous_solution_of_critical_point :
    ¬ ∃ f : ℝ → UnitAddTorus (Fin 2) → ℝ, Continuous (Function.uncurry f) ∧
      ∀ x, IsFlowSolution ![x ^ 2, 1] (f x) fun z ↦ x * (AddCircle.fourier 1 (z 0)).re := by
  sorry

end TauCetiRoadmap.LinearFlowsOnToriAndSmallDivisors

/-! ## Mathlib declarations named in the README -/

#check @UnitAddTorus.mFourierCoeff
#check @UnitAddTorus.mFourierBasis
#check @UnitAddTorus.span_mFourier_closure_eq_top
#check @UnitAddTorus.hasSum_sq_mFourierCoeff
#check @Liouville
#check @LiouvilleWith
#check @forall_liouvilleWith_iff
#check @Flow
#check @residual
#check @dense_iInter_of_isOpen
#check @MeasureTheory.measure_limsup_cofinite_eq_zero
#check @contDiff_tsum
#check @hasDerivAt_integral_of_dominated_loc_of_deriv_le
#check @LowerSemicontinuous
