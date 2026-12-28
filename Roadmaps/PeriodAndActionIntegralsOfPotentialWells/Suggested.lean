import Mathlib

/-!
Suggested statements for the roadmap `PeriodAndActionIntegralsOfPotentialWells`.
The roadmap is `README.md`; this file fixes the form of its main statements.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace TauCetiRoadmap.PeriodAndActionIntegralsOfPotentialWells

/-! ## Layer 1: level integrals -/

section Level

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The level integral `Γ(α)⁻¹ ∫_{U < E} (E - U)^(α - 1) dμ`, with values in `[0, ∞]`. -/
def levelIntegral (α : ℝ) (μ : Measure X) (U : X → ℝ) (E : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x | U x < E}, ENNReal.ofReal ((E - U x) ^ (α - 1) / Real.Gamma α) ∂μ

/-- §1.1. The semigroup law. -/
theorem lintegral_levelIntegral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ : Measure X) [SFinite μ]
    {U : X → ℝ} (hU : Measurable U) (E : ℝ) :
    ∫⁻ s in Iio E, ENNReal.ofReal ((E - s) ^ (β - 1) / Real.Gamma β) * levelIntegral α μ U s =
      levelIntegral (α + β) μ U E := by
  sorry

/-- §1.2. Level integrals of one order determine the measures of the sublevel sets. -/
theorem measure_sublevel_eq_of_levelIntegral_eq {α c E₁ : ℝ} (hα : 0 < α)
    {μ : Measure X} {ν : Measure Y} {U : X → ℝ} {V : Y → ℝ} (hU : Measurable U)
    (hV : Measurable V) (hcU : ∀ x, c ≤ U x) (hcV : ∀ y, c ≤ V y)
    (hμ : ∀ z < E₁, μ {x | U x < z} ≠ ⊤) (hν : ∀ z < E₁, ν {y | V y < z} ≠ ⊤)
    (h : ∀ᵐ E ∂volume.restrict (Iio E₁), levelIntegral α μ U E = levelIntegral α ν V E)
    {z : ℝ} (hz : z ≤ E₁) : μ {x | U x < z} = ν {y | V y < z} := by
  sorry

end Level

/-! ## Layer 2: wells -/

/-- `U` has a well on the open interval `I` with bottom `x₀`. -/
structure IsWell (U : ℝ → ℝ) (I : Set ℝ) (x₀ : ℝ) : Prop where
  isOpen : IsOpen I
  ordConnected : I.OrdConnected
  mem : x₀ ∈ I
  continuousOn : ContinuousOn U I
  strictAntiOn : StrictAntiOn U (I ∩ Iic x₀)
  strictMonoOn : StrictMonoOn U (I ∩ Ici x₀)

/-- The energies above the bottom that the potential takes on both sides of the bottom. -/
def wellEnergies (U : ℝ → ℝ) (I : Set ℝ) (x₀ : ℝ) : Set ℝ :=
  {E | U x₀ < E ∧ (∃ l ∈ I, l < x₀ ∧ U l = E) ∧ ∃ r ∈ I, x₀ < r ∧ U r = E}

/-- The left turning point. -/
def turningLeft (U : ℝ → ℝ) (I : Set ℝ) (E : ℝ) : ℝ := sInf {x ∈ I | U x < E}

/-- The right turning point. -/
def turningRight (U : ℝ → ℝ) (I : Set ℝ) (E : ℝ) : ℝ := sSup {x ∈ I | U x < E}

/-- The weighted time integral `√2 ∫_{U < E} f / √(E - U)`. -/
def wellIntegral (U : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (E : ℝ) : ℝ :=
  √2 * ∫ x in {x ∈ I | U x < E}, f x / √(E - U x)

/-- The period. -/
def wellPeriod (U : ℝ → ℝ) (I : Set ℝ) (E : ℝ) : ℝ := wellIntegral U I (fun _ => 1) E

/-- The action `2 ∫_{U < E} √(2(E - U))`. -/
def wellAction (U : ℝ → ℝ) (I : Set ℝ) (E : ℝ) : ℝ :=
  2 * ∫ x in {x ∈ I | U x < E}, √(2 * (E - U x))

variable {E : ℝ} {U : ℝ → ℝ} {I : Set ℝ} {x₀ : ℝ}

/-- §2.2. Differentiability in the energy. -/
theorem contDiffAt_wellIntegral (n : ℕ) (hw : IsWell U I x₀) (hE : E ∈ wellEnergies U I x₀)
    (hUl : ContDiffAt ℝ (n + 1) U (turningLeft U I E))
    (hUr : ContDiffAt ℝ (n + 1) U (turningRight U I E)) {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hfl : ContDiffAt ℝ n f (turningLeft U I E)) (hfr : ContDiffAt ℝ n f (turningRight U I E))
    (hl : deriv U (turningLeft U I E) ≠ 0)
    (hr : deriv U (turningRight U I E) ≠ 0) :
    ContDiffAt ℝ n (wellIntegral U I f) E := by
  sorry

/-- §2.2. Joint differentiability in the energy and a parameter. -/
theorem contDiffAt_wellIntegral_param (n : ℕ) {W F : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {s : ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hs : s ∈ S)
    (hW : ContDiffOn ℝ (n + 1) (fun q : ℝ × ℝ => W q.1 q.2) (S ×ˢ I))
    (hF : ContDiffOn ℝ n (fun q : ℝ × ℝ => F q.1 q.2) (S ×ˢ I))
    (hw : ∀ t ∈ S, IsWell (W t) I (b t)) (hE : E ∈ wellEnergies (W s) I (b s))
    (hl : deriv (W s) (turningLeft (W s) I E) ≠ 0)
    (hr : deriv (W s) (turningRight (W s) I E) ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => wellIntegral (W p.2) I (F p.2) p.1) (E, s) := by
  sorry

/-- §2.3. The derivative of the action is the period. -/
theorem hasDerivAt_wellAction (hw : IsWell U I x₀) (hE : E ∈ wellEnergies U I x₀)
    (hUl : ContDiffAt ℝ 1 U (turningLeft U I E)) (hUr : ContDiffAt ℝ 1 U (turningRight U I E))
    (hl : deriv U (turningLeft U I E) ≠ 0)
    (hr : deriv U (turningRight U I E) ≠ 0) :
    HasDerivAt (wellAction U I) (wellPeriod U I E) E := by
  sorry

/-- §2.3. The derivative of the action with respect to a parameter. -/
theorem hasDerivAt_wellAction_param {W : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {s : ℝ}
    {S : Set ℝ} (hS : IsOpen S) (hs : s ∈ S)
    (hW : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => W q.1 q.2) (S ×ˢ I))
    (hw : ∀ t ∈ S, IsWell (W t) I (b t)) (hE : E ∈ wellEnergies (W s) I (b s))
    (hl : deriv (W s) (turningLeft (W s) I E) ≠ 0)
    (hr : deriv (W s) (turningRight (W s) I E) ≠ 0) :
    HasDerivAt (fun t => wellAction (W t) I E)
      (-wellIntegral (W s) I (fun x => deriv (fun t => W t x) s) E) s := by
  sorry

/-- §2.4. Motions in the well have the least period `wellPeriod`. -/
theorem isLeast_period (hw : IsWell U I x₀) (hU : ContDiffOn ℝ 1 U I)
    (hE : E ∈ wellEnergies U I x₀) (hl : deriv U (turningLeft U I E) ≠ 0)
    (hr : deriv U (turningRight U I E) ≠ 0) {x v : ℝ → ℝ} (hxI : ∀ t, x t ∈ I)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-deriv U (x t)) t)
    (h0 : v 0 ^ 2 / 2 + U (x 0) = E) :
    IsLeast {T | 0 < T ∧ Function.Periodic x T} (wellPeriod U I E) := by
  sorry

/-! ## Layer 3: the bottom and the separatrix -/

/-- §3.1. The limit of small oscillations. -/
theorem tendsto_wellPeriod_bottom (hw : IsWell U I x₀) (hU : ContDiffAt ℝ 2 U x₀)
    (hk : 0 < iteratedDeriv 2 U x₀) :
    Tendsto (wellPeriod U I) (𝓝[>] (U x₀)) (𝓝 (2 * Real.pi * (√(iteratedDeriv 2 U x₀))⁻¹)) := by
  sorry

/-- §3.1. For an analytic potential the period is analytic up to the bottom. -/
theorem exists_analyticAt_wellPeriod (hw : IsWell U I x₀) (hU : AnalyticAt ℝ U x₀)
    (hk : 0 < iteratedDeriv 2 U x₀) :
    ∃ P : ℝ → ℝ, AnalyticAt ℝ P (U x₀) ∧ ∀ᶠ E in 𝓝[>] (U x₀), wellPeriod U I E = P E := by
  sorry

/-- §3.2. The logarithm and the constant term at a nondegenerate extremum, from both sides. -/
theorem tendsto_integral_inv_sqrt_add_log {V : ℝ → ℝ} {k L : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hV : ContDiffOn ℝ 3 V (Icc 0 L)) (h0 : V 0 = 0) (h1 : derivWithin V (Icc 0 L) 0 = 0)
    (h2 : iteratedDerivWithin 2 V (Icc 0 L) 0 = k) (hpos : ∀ y ∈ Ioc 0 L, 0 < V y) :
    let C := (√(2 * k))⁻¹ * Real.log (2 * k * L ^ 2) +
      ∫ y in (0)..L, ((√(V y))⁻¹ - √(2 / k) / y)
    Tendsto (fun e => (∫ y in {y ∈ Icc 0 L | e < V y}, (√(V y - e))⁻¹) +
        (√(2 * k))⁻¹ * Real.log e) (𝓝[>] 0) (𝓝 C) ∧
      Tendsto (fun e => (∫ y in Icc 0 L, (√(V y + e))⁻¹) +
        (√(2 * k))⁻¹ * Real.log e) (𝓝[>] 0) (𝓝 C) := by
  sorry

/-- §3.3. The power law at a degenerate extremum. -/
theorem tendsto_integral_inv_sqrt_degenerate {V : ℝ → ℝ} {c p L : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hp : 2 < p) (hV : ContDiffOn ℝ 1 V (Icc 0 L)) (hpos : ∀ y ∈ Ioc 0 L, 0 < V y)
    (hd : Tendsto (fun y => derivWithin V (Icc 0 L) y / y ^ (p - 1)) (𝓝[>] 0) (𝓝 (c * p)))
    (h0 : V 0 = 0) :
    Tendsto (fun e => e ^ (1 / 2 - 1 / p) * ∫ y in {y ∈ Icc 0 L | e < V y}, (√(V y - e))⁻¹)
      (𝓝[>] 0) (𝓝 (c ^ (-1 / p) * √Real.pi * Real.Gamma (1 / 2 - 1 / p) /
        (p * Real.Gamma (1 - 1 / p)))) := by
  sorry

/-! ## Layer 4: the inverse problem -/

/-- §4.1. The width of the well from the period. -/
theorem turningRight_sub_turningLeft (hw : IsWell U I x₀)
    (hE : E ∈ wellEnergies U I x₀) :
    turningRight U I E - turningLeft U I E =
      (Real.pi * √2)⁻¹ * ∫ s in (U x₀)..E, wellPeriod U I s / √(E - s) := by
  sorry

/-- §4.2. Two wells have the same periods if and only if they have the same widths. -/
theorem wellPeriod_eq_iff_width_eq {V : ℝ → ℝ} {J : Set ℝ} {y₀ E₁ : ℝ}
    (hU : IsWell U I x₀) (hV : IsWell V J y₀) (h0 : U x₀ = V y₀)
    (hEU : Ioo (U x₀) E₁ ⊆ wellEnergies U I x₀) (hEV : Ioo (U x₀) E₁ ⊆ wellEnergies V J y₀) :
    (∀ E ∈ Ioo (U x₀) E₁, wellPeriod U I E = wellPeriod V J E) ↔
      ∀ E ∈ Ioo (U x₀) E₁, turningRight U I E - turningLeft U I E =
        turningRight V J E - turningLeft V J E := by
  sorry

/-- §4.3. Isochronous wells. -/
theorem wellPeriod_const_iff {T E₁ : ℝ} (hT : 0 < T) (hw : IsWell U I x₀)
    (hE : Ioo (U x₀) E₁ ⊆ wellEnergies U I x₀) :
    (∀ E ∈ Ioo (U x₀) E₁, wellPeriod U I E = T) ↔
      ∀ E ∈ Ioo (U x₀) E₁,
        turningRight U I E - turningLeft U I E = T / Real.pi * √(2 * (E - U x₀)) := by
  sorry

/-- §4.4. An even well with a prescribed period. -/
theorem exists_even_well {T : ℝ → ℝ} {E₁ : ℝ} (hE₁ : 0 < E₁)
    (hT : ContinuousOn T (Ioo 0 E₁)) (hpos : ∀ s ∈ Ioo 0 E₁, 0 < T s)
    (hmono : MonotoneOn (fun s => √s * T s) (Ioo 0 E₁))
    (hzero : Tendsto (fun s => √s * T s) (𝓝[>] 0) (𝓝 0)) :
    ∃ (V : ℝ → ℝ) (J : Set ℝ), IsWell V J 0 ∧ V 0 = 0 ∧ (∀ x, V (-x) = V x) ∧
      Ioo 0 E₁ ⊆ wellEnergies V J 0 ∧
      ∀ s ∈ Ioo 0 E₁, wellPeriod V J s = T s := by
  sorry

/-! ## Layer 5: integrals over balls -/

/-- §5.1. The integral over a ball is a fractional integral of order `d / 2`. -/
theorem integral_energy_eq {d : ℕ} (hd : 0 < d) {G : ℝ → ℝ} {φ : ℝ} (hφ : 0 < φ)
    (hG : ContinuousOn G (Icc 0 φ)) :
    ∫ v in {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ^ 2 / 2 < φ}, G (φ - ‖v‖ ^ 2 / 2) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
        ∫ y in (0)..φ, (φ - y) ^ ((d : ℝ) / 2 - 1) * G y := by
  sorry

/-- §5.2. The integrals determine the function. -/
theorem eqOn_of_integral_energy_eq {d : ℕ} (hd : 0 < d) {G₁ G₂ : ℝ → ℝ} {ψ : ℝ} (hψ : 0 < ψ)
    (h₁ : ContinuousOn G₁ (Icc 0 ψ)) (h₂ : ContinuousOn G₂ (Icc 0 ψ))
    (h : ∀ φ ∈ Ioo 0 ψ,
      ∫ v in {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ^ 2 / 2 < φ}, G₁ (φ - ‖v‖ ^ 2 / 2) =
      ∫ v in {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ^ 2 / 2 < φ}, G₂ (φ - ‖v‖ ^ 2 / 2)) :
    EqOn G₁ G₂ (Icc 0 ψ) := by
  sorry

/-! ## Library declarations named in the README -/

#check @AnalyticAt
#check @Complex.betaIntegral
#check @ContDiffAt
#check @ContDiffAt.toOpenPartialHomeomorph
#check @EuclideanSpace.volume_ball
#check @Function.Periodic
#check @HasStrictFDerivAt.toOpenPartialHomeomorph
#check @IntervalIntegrable.ae_hasDerivAt_integral
#check @MeasureTheory.Measure.map
#check @MeasureTheory.Measure.prod_apply
#check @MeasureTheory.Measure.toSphere
#check @MeasureTheory.Measure.withDensity
#check @MeasureTheory.integral_image_eq_integral_abs_deriv_smul
#check @MeasureTheory.lintegral
#check @MeasureTheory.tendsto_integral_filter_of_dominated_convergence
#check @Monotone
#check @Real.Gamma
#check @Real.arsinh
#check @Real.volume_Ioo
#check @StrictMonoOn
#check @hasDerivAt_integral_of_dominated_loc_of_deriv_le
#check @hasFDerivAt_integral_of_dominated_loc_of_lip'
#check @intermediate_value_Icc

end TauCetiRoadmap.PeriodAndActionIntegralsOfPotentialWells
