import Mathlib
import TauCeti.Analysis.Calculus.BumpFunction.LogLipschitz
import TauCeti.Analysis.ODE.Gronwall.Bihari
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Dynamics.Flow.LogLipschitz
import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Dynamics.Flow.Volume
import TauCeti.MeasureTheory.Measure.UniformLimit
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Flow
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Suggested statements: the Vlasov–Poisson system and mean-field limits

`README.md` is the definitive specification of this roadmap. This file gives suggested forms of its
definitions and of the headline theorems that carry a Lean name; it is not an exhaustive checklist,
and the targets that the README states without a form here are targets of the same standing.

The kernel `K : Z → Z → Z` gives the velocity `∫ K z y ∂μ y` of a particle at `z`. A mean-field flow
follows this velocity for the image of the initial measure under the flow itself. The Vlasov
equation is the case `Z = E × E` and `K (x, v) (y, w) = (v, F (x - y))`, and the Vlasov–Poisson
system has for `F` a multiple of the Coulomb kernel on `ℝ³`.
-/

open MeasureTheory Set Filter Topology Function ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
open TauCeti.Probability (empiricalMeasureOfFintype)

noncomputable section

namespace TauCetiRoadmap.VlasovPoissonAndMeanFieldLimits

/-! ## Layer 1: the mean-field equation of a Lipschitz kernel -/

section MeanField

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]

/-- The velocity at `z` that the kernel `K` and the measure `μ` produce. -/
def meanFieldVelocity (K : Z → Z → Z) (μ : Measure Z) (z : Z) : Z :=
  ∫ y, K z y ∂μ

/-- `K` is Lipschitz in each variable, with the constants `L₁` and `L₂`. -/
structure IsLipschitzKernel (K : Z → Z → Z) (L₁ L₂ : ℝ≥0) : Prop where
  left : ∀ y, LipschitzWith L₁ (K · y)
  right : ∀ z, LipschitzWith L₂ (K z)

/-- `Φ` is a mean-field flow of the kernel `K` and the initial measure `μ₀` on the set `S` of times.
The derivative is one-sided at an end point of `S`. -/
structure IsMeanFieldFlowOn (K : Z → Z → Z) (μ₀ : Measure Z) (Φ : ℝ → Z → Z) (S : Set ℝ) :
    Prop where
  initial : ∀ z, Φ 0 z = z
  growth : ∀ T, ∃ C : ℝ, ∀ t ∈ S, |t| ≤ T → ∀ z, ‖Φ t z‖ ≤ C * (1 + ‖z‖)
  continuousOn : ContinuousOn (uncurry Φ) (S ×ˢ univ)
  hasDerivWithinAt : ∀ t ∈ S, ∀ z,
    HasDerivWithinAt (Φ · z) (∫ y, K (Φ t z) (Φ t y) ∂μ₀) S t

/-- `μ` is a curve of probability measures, continuous in the Wasserstein distance `W₁`, that solves
the mean-field equation on `[a, b]`. -/
structure IsMeanFieldSolutionOn [FiniteDimensional ℝ Z] [BorelSpace Z] (K : Z → Z → Z)
    (μ : ℝ → Measure Z) (a b : ℝ) : Prop where
  isProbabilityMeasure : ∀ t ∈ Icc a b, IsProbabilityMeasure (μ t)
  hasFiniteMoment : ∀ t ∈ Icc a b, TauCeti.HasFiniteMoment 1 (μ t)
  tendsto : ∀ t ∈ Icc a b,
    Tendsto (fun s ↦ TauCeti.wassersteinEDist 1 (μ s) (μ t)) (𝓝[Icc a b] t) (𝓝 0)
  isContinuityEquation :
    TauCeti.IsContinuityEquation μ (fun t ↦ meanFieldVelocity K (μ t)) a b

/-- `z` is a solution of the system of particles with the indices `ι`, in which each pair interacts
with the strength `1 / N`. The sum contains the term `j = i`. -/
structure IsParticleSolutionOn {ι : Type*} [Fintype ι] (K : Z → Z → Z) (z : ℝ → ι → Z)
    (S : Set ℝ) : Prop where
  hasDerivWithinAt : ∀ t ∈ S, ∀ i,
    HasDerivWithinAt (z · i) ((Fintype.card ι : ℝ)⁻¹ • ∑ j, K (z t i) (z t j)) S t

variable [FiniteDimensional ℝ Z] [BorelSpace Z] {K : Z → Z → Z} {L₁ L₂ : ℝ≥0}
  {μ₀ ν₀ : Measure Z} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] {Φ Ψ : ℝ → Z → Z}

/-! ### 1.1 The mean-field flow -/

#check @ODE_solution_unique_of_mem_Icc_right
#check @gronwallBound
#check @TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
#check @TauCeti.timeDependentFlow
#check @TauCeti.HasFiniteMoment
#check @TauCeti.wassersteinEDist_triangle

/-- The velocity is Lipschitz in the position. -/
theorem lipschitzWith_meanFieldVelocity (hK : IsLipschitzKernel K L₁ L₂)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) : LipschitzWith L₁ (meanFieldVelocity K μ₀) := by
  sorry

/-- The velocity is Lipschitz in the measure, for the Wasserstein distance. -/
theorem norm_meanFieldVelocity_sub_le (hK : IsLipschitzKernel K L₁ L₂)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hν : TauCeti.HasFiniteMoment 1 ν₀) (z : Z) :
    ‖meanFieldVelocity K μ₀ z - meanFieldVelocity K ν₀ z‖ₑ ≤
      L₂ * TauCeti.wassersteinEDist 1 μ₀ ν₀ := by
  sorry

/-- Existence of the mean-field flow for all times. -/
theorem exists_isMeanFieldFlowOn (hK : IsLipschitzKernel K L₁ L₂)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) : ∃ Φ, IsMeanFieldFlowOn K μ₀ Φ univ := by
  sorry

/-- Uniqueness of the mean-field flow on an interval that contains the initial time. -/
theorem IsMeanFieldFlowOn.eqOn {S : Set ℝ} (hK : IsLipschitzKernel K L₁ L₂)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hS : S.OrdConnected) (h0 : 0 ∈ S)
    (hΦ : IsMeanFieldFlowOn K μ₀ Φ S) (hΨ : IsMeanFieldFlowOn K μ₀ Ψ S) : EqOn Φ Ψ S := by
  sorry

/-- The flow from the time `s` on is the flow of the measure at the time `s`. -/
theorem IsMeanFieldFlowOn.comp (hK : IsLipschitzKernel K L₁ L₂)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hΦ : IsMeanFieldFlowOn K μ₀ Φ univ) (s : ℝ)
    (hΨ : IsMeanFieldFlowOn K (μ₀.map (Φ s)) Ψ univ) (t : ℝ) : Φ (s + t) = Ψ t ∘ Φ s := by
  sorry

/-- Each time map of the mean-field flow is a homeomorphism. -/
theorem IsMeanFieldFlowOn.exists_homeomorph (hK : IsLipschitzKernel K L₁ L₂)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hΦ : IsMeanFieldFlowOn K μ₀ Φ univ) (t : ℝ) :
    ∃ e : Z ≃ₜ Z, ⇑e = Φ t := by
  sorry

/-! ### 1.2 Solutions as curves of measures -/

#check @TauCeti.IsContinuityEquation
#check @TauCeti.IsFlowOn.isContinuityEquation_map

/-- The images of the initial measure under the flow solve the mean-field equation. -/
theorem IsMeanFieldFlowOn.isMeanFieldSolutionOn (hK : IsLipschitzKernel K L₁ L₂)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hΦ : IsMeanFieldFlowOn K μ₀ Φ univ) (a b : ℝ) :
    IsMeanFieldSolutionOn K (fun t ↦ μ₀.map (Φ t)) a b := by
  sorry

/-- Every solution on an interval that contains the time zero is the image of its value at zero
under the mean-field flow. -/
theorem IsMeanFieldSolutionOn.eq_map {μ : ℝ → Measure Z} {a b : ℝ}
    (hK : IsLipschitzKernel K L₁ L₂) (hμ : IsMeanFieldSolutionOn K μ a b) (h0 : 0 ∈ Icc a b)
    (hΦ : IsMeanFieldFlowOn K (μ 0) Φ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    μ t = (μ 0).map (Φ t) := by
  sorry

/-- An affine bijection that commutes with the kernel up to the sign `σ` maps the flow to a flow,
with the time reversed if `σ = -1`. -/
theorem IsMeanFieldFlowOn.map_symmetry (hΦ : IsMeanFieldFlowOn K μ₀ Φ univ) (R : Z ≃ᵃ[ℝ] Z)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : ∀ x y, K (R x) (R y) = σ • R.linear (K x y)) :
    IsMeanFieldFlowOn K (μ₀.map R) (fun t ↦ R ∘ Φ (σ * t) ∘ R.symm) univ := by
  sorry

/-! ### 1.3 Dobrushin's estimate -/

#check @TauCeti.wassersteinEDist_map_le_eLpNorm

/-- Dobrushin's estimate for a coupling of the initial measures. -/
theorem IsMeanFieldFlowOn.lintegral_edist_le (hK : IsLipschitzKernel K L₁ L₂)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hν : TauCeti.HasFiniteMoment 1 ν₀)
    (hΦ : IsMeanFieldFlowOn K μ₀ Φ univ) (hΨ : IsMeanFieldFlowOn K ν₀ Ψ univ)
    {π : Measure (Z × Z)} (hπ : TauCeti.IsCoupling π μ₀ ν₀) (t : ℝ) :
    ∫⁻ q, edist (Φ t q.1) (Ψ t q.2) ∂π ≤
      ENNReal.ofReal (Real.exp ((L₁ + L₂) * |t|)) * ∫⁻ q, edist q.1 q.2 ∂π := by
  sorry

/-- **Dobrushin's estimate.** -/
theorem wassersteinEDist_map_le_exp_mul (hK : IsLipschitzKernel K L₁ L₂)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hν : TauCeti.HasFiniteMoment 1 ν₀)
    (hΦ : IsMeanFieldFlowOn K μ₀ Φ univ) (hΨ : IsMeanFieldFlowOn K ν₀ Ψ univ) (t : ℝ) :
    TauCeti.wassersteinEDist 1 (μ₀.map (Φ t)) (ν₀.map (Ψ t)) ≤
      ENNReal.ofReal (Real.exp ((L₁ + L₂) * |t|)) * TauCeti.wassersteinEDist 1 μ₀ ν₀ := by
  sorry

/-! ### 1.4 Particle systems and the mean-field limit -/

#check @TauCeti.Probability.empiricalMeasureOfFintype
#check @TauCeti.Probability.empiricalMeasure
#check @TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae

/-- The particle system has a unique solution for all times. -/
theorem exists_isParticleSolutionOn {ι : Type*} [Fintype ι] (hK : IsLipschitzKernel K L₁ L₂)
    (z₀ : ι → Z) : ∃! z : ℝ → ι → Z, z 0 = z₀ ∧ IsParticleSolutionOn K z univ := by
  sorry

/-- The particles follow the mean-field flow of their empirical measure, and the empirical measure
is transported by this flow. -/
theorem IsParticleSolutionOn.eq_flow {ι : Type*} [Fintype ι] [Nonempty ι]
    (hK : IsLipschitzKernel K L₁ L₂) {z : ℝ → ι → Z} (hz : IsParticleSolutionOn K z univ)
    (hΦ : IsMeanFieldFlowOn K (empiricalMeasureOfFintype (z 0) : Measure Z) Φ univ)
    (t : ℝ) : (∀ i, z t i = Φ t (z 0 i)) ∧
      (empiricalMeasureOfFintype (z t) : Measure Z) =
        (empiricalMeasureOfFintype (z 0) : Measure Z).map (Φ t) := by
  sorry

/-- **The mean-field limit.** -/
theorem tendsto_wassersteinEDist_empirical (hK : IsLipschitzKernel K L₁ L₂)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hΦ : IsMeanFieldFlowOn K μ₀ Φ univ)
    {z : (N : ℕ) → ℝ → Fin (N + 1) → Z} (hz : ∀ N, IsParticleSolutionOn K (z N) univ)
    (h0 : Tendsto (fun N ↦ TauCeti.wassersteinEDist 1
      (empiricalMeasureOfFintype (z N 0) : Measure Z) μ₀) atTop (𝓝 0)) (T : ℝ) :
    Tendsto (fun N ↦ ⨆ t ∈ Icc (-T) T, TauCeti.wassersteinEDist 1
      (empiricalMeasureOfFintype (z N t) : Measure Z) (μ₀.map (Φ t))) atTop (𝓝 0) := by
  sorry

/-- The mean-field limit for almost every sample of independent initial values. -/
theorem ae_tendsto_wassersteinEDist_empirical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hK : IsLipschitzKernel K L₁ L₂) (hμ : TauCeti.HasFiniteMoment 1 μ₀)
    (hΦ : IsMeanFieldFlowOn K μ₀ Φ univ) {Y : ℕ → Ω → Z} (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) μ₀ P) {z : (N : ℕ) → Ω → ℝ → Fin (N + 1) → Z}
    (hz : ∀ N ω, IsParticleSolutionOn K (z N ω) univ) (h0 : ∀ N ω i, z N ω 0 i = Y i ω) :
    ∀ᵐ ω ∂P, ∀ T, Tendsto (fun N ↦ ⨆ t ∈ Icc (-T) T, TauCeti.wassersteinEDist 1
      (empiricalMeasureOfFintype (z N ω t) : Measure Z) (μ₀.map (Φ t))) atTop (𝓝 0) := by
  sorry

/-! ### 1.5 Propagation of chaos -/

#check @ProbabilityTheory.strong_law_Lp

/-- For independent initial values the expected distance to the solution tends to zero. -/
theorem tendsto_lintegral_wassersteinEDist_empirical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hK : IsLipschitzKernel K L₁ L₂) (hμ : TauCeti.HasFiniteMoment 1 μ₀)
    (hΦ : IsMeanFieldFlowOn K μ₀ Φ univ) {Y : ℕ → Ω → Z} (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) μ₀ P) {z : (N : ℕ) → Ω → ℝ → Fin (N + 1) → Z}
    (hz : ∀ N ω, IsParticleSolutionOn K (z N ω) univ) (h0 : ∀ N ω i, z N ω 0 i = Y i ω) (t : ℝ) :
    Tendsto (fun N ↦ ∫⁻ ω, TauCeti.wassersteinEDist 1
      (empiricalMeasureOfFintype (z N ω t) : Measure Z) (μ₀.map (Φ t)) ∂P) atTop (𝓝 0) := by
  sorry

/-- **Propagation of chaos.** For independent initial values, the joint law at the time `t` of the
first `k` particles converges to the product of `k` copies of the solution. The statement is the
convergence of the integrals of bounded continuous functions. -/
theorem tendsto_marginal_particle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hK : IsLipschitzKernel K L₁ L₂) (hμ : TauCeti.HasFiniteMoment 1 μ₀)
    (hΦ : IsMeanFieldFlowOn K μ₀ Φ univ) {Y : ℕ → Ω → Z} (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) μ₀ P) {z : (N : ℕ) → Ω → ℝ → Fin (N + 1) → Z}
    (hz : ∀ N ω, IsParticleSolutionOn K (z N ω) univ) (h0 : ∀ N ω i, z N ω 0 i = Y i ω)
    (t : ℝ) (k : ℕ) (g : BoundedContinuousFunction (Fin k → Z) ℝ) :
    Tendsto (fun N ↦ ∫ ω, g (fun i ↦ z (N + k) ω t (Fin.castLE (by omega) i)) ∂P) atTop
      (𝓝 (∫ y, g y ∂Measure.pi fun _ : Fin k ↦ μ₀.map (Φ t))) := by
  sorry

end MeanField

/-! ## Layer 2: the Vlasov equation on phase space -/

section Vlasov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The kernel on phase space for the force `F (x - y)` between the particles at `x` and `y`. -/
def vlasovKernel (F : E → E) (z y : E × E) : E × E :=
  (z.2, F (z.1 - y.1))

/-- The field of the force `F` and the spatial measure `ρ`. -/
def pairForce [MeasurableSpace E] (F : E → E) (ρ : Measure E) (x : E) : E :=
  ∫ y, F (x - y) ∂ρ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : E → E} {L : ℝ≥0}
  {μ₀ : Measure (E × E)} [IsProbabilityMeasure μ₀] {Φ : ℝ → E × E → E × E}

/-! ### 2.1 The flow on phase space -/

#check @TauCeti.IsFlowOn.measurePreserving
#check @TauCeti.IsFlowOn.tendstoUniformlyOn_of_logLipschitzWith
#check @MeasureTheory.MeasurePreserving.of_tendstoUniformly

/-- The kernel on phase space is Lipschitz if the force is. -/
theorem isLipschitzKernel_vlasovKernel (hF : LipschitzWith L F) :
    IsLipschitzKernel (vlasovKernel F) (max 1 L) L := by
  sorry

/-- The equation of the flow is Newton's equation in the force of the spatial measure. -/
theorem IsMeanFieldFlowOn.hasDerivAt_vlasov (hF : LipschitzWith L F)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ)
    (t : ℝ) (z : E × E) :
    HasDerivAt (Φ · z)
      ((Φ t z).2, pairForce F ((μ₀.map (Φ t)).map Prod.fst) (Φ t z).1) t := by
  sorry

/-- The flow of the Vlasov equation preserves the volume of phase space. -/
theorem measurePreserving_vlasovFlow (hF : LipschitzWith L F)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ)
    (t : ℝ) : MeasurePreserving (Φ t) := by
  sorry

/-- The density is constant along the flow. -/
theorem map_withDensity_vlasovFlow (hF : LipschitzWith L F) {f₀ : E × E → ℝ≥0∞}
    (hf₀ : Measurable f₀) (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hμf : μ₀ = volume.withDensity f₀)
    (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ) (t : ℝ) :
    μ₀.map (Φ t) = volume.withDensity (f₀ ∘ invFun (Φ t)) := by
  sorry

/-- Every integral of a function of the density is constant. -/
theorem lintegral_comp_vlasovDensity (hF : LipschitzWith L F) {f₀ : E × E → ℝ≥0∞}
    (hf₀ : Measurable f₀) (hμ : TauCeti.HasFiniteMoment 1 μ₀)
    (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ) {G : ℝ≥0∞ → ℝ≥0∞} (hG : Measurable G)
    (t : ℝ) : ∫⁻ z, G (f₀ (invFun (Φ t) z)) = ∫⁻ z, G (f₀ z) := by
  sorry

/-- Reversal of the velocities reverses the time. -/
theorem vlasovFlow_neg (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ) :
    IsMeanFieldFlowOn (vlasovKernel F) (μ₀.map fun z ↦ (z.1, -z.2))
      (fun t z ↦ ((Φ (-t) (z.1, -z.2)).1, -(Φ (-t) (z.1, -z.2)).2)) univ := by
  sorry

/-- Galilean invariance. -/
theorem vlasovFlow_galilean (hF : LipschitzWith L F) (hμ : TauCeti.HasFiniteMoment 1 μ₀)
    (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ) (a u : E) :
    IsMeanFieldFlowOn (vlasovKernel F) (μ₀.map fun z ↦ (z.1 + a, z.2 + u))
      (fun t z ↦ Φ t (z.1 - a, z.2 - u) + (a + t • u, u)) univ := by
  sorry

/-! ### 2.2 Classical solutions -/

#check @TauCeti.IsFlowOn.differentiable
#check @TauCeti.IsFlowOn.hasDerivWithinAt_fderiv
#check @TauCeti.IsFlowOn.continuousOn_fderiv
#check @TauCeti.IsFlowOn.det_fderiv
#check @HasStrictFDerivAt.to_localInverse
#check @hasFDerivAt_integral_of_dominated_of_fderiv_le
#check @integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable

/-- The flow of a field with a continuous bounded derivative in space, and the inverse of the flow,
are of class `C¹` in time and space. -/
theorem contDiffOn_flow {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {S : Set ℝ} (hS : S.OrdConnected) (hS' : S.Nontrivial) (h0 : 0 ∈ S)
    {b : ℝ → Z → Z} {K : ℝ≥0} (hb : ContinuousOn (uncurry b) (S ×ˢ univ))
    (hd : ∀ t ∈ S, Differentiable ℝ (b t))
    (hD : ContinuousOn (fun p : ℝ × Z ↦ fderiv ℝ (b p.1) p.2) (S ×ˢ univ))
    (hK : ∀ t ∈ S, LipschitzWith K (b t)) {Ψ : ℝ → Z → Z} (hΨ0 : ∀ z, Ψ 0 z = z)
    (hΨ : ∀ t ∈ S, ∀ z, HasDerivWithinAt (Ψ · z) (b t (Ψ t z)) S t) :
    ContDiffOn ℝ 1 (uncurry Ψ) (S ×ˢ univ) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × Z ↦ invFun (Ψ p.1) p.2) (S ×ˢ univ) := by
  sorry

/-- The density of a solution with data and force of class `C¹` is a classical solution. -/
theorem hasFDerivAt_vlasovDensity (hF : LipschitzWith L F) (hF' : ContDiff ℝ 1 F)
    {f₀ : E × E → ℝ} (hf₀ : ContDiff ℝ 1 f₀) (hpos : ∀ z, 0 ≤ f₀ z)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀)
    (hμf : μ₀ = volume.withDensity fun z ↦ ENNReal.ofReal (f₀ z))
    (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ) :
    ContDiff ℝ 1 (fun p : ℝ × E × E ↦ f₀ (invFun (Φ p.1) p.2)) ∧
      ∀ t z, fderiv ℝ (fun p : ℝ × E × E ↦ f₀ (invFun (Φ p.1) p.2)) (t, z)
        (1, z.2, pairForce F ((μ₀.map (Φ t)).map Prod.fst) z.1) = 0 := by
  sorry

/-- `f` is a function of class `C¹` for times in `S`, with supports that are bounded uniformly on
compact sets of times, that satisfies `∂ₜf + v·∇ₓf + b·∇ᵥf = 0` with the force `b`. -/
structure IsPhaseTransportOn (b : ℝ → E → E) (f : ℝ → E × E → ℝ) (S : Set ℝ) : Prop where
  continuousOn_force : ContinuousOn (uncurry b) (S ×ˢ univ)
  contDiffOn : ContDiffOn ℝ 1 (uncurry f) (S ×ˢ univ)
  support_subset : ∀ J ⊆ S, IsCompact J → ∃ B : ℝ, ∀ t ∈ J, ∀ z, f t z ≠ 0 → ‖z‖ ≤ B
  transport : ∀ t ∈ S, ∀ z : E × E,
    derivWithin (f · z) S t + fderiv ℝ (f t) z (z.2, b t z.1) = 0

/-- The velocity moments of `f` are of class `C¹` in time and space. The density, the current and
the stress are the cases `g v = 1`, `g v = v` and `g v = ⟪e, v⟫ • v`. -/
theorem IsPhaseTransportOn.contDiffOn_moment {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {b : ℝ → E → E} {f : ℝ → E × E → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hS' : S.Nontrivial) (hf : IsPhaseTransportOn b f S) {g : E → G} (hg : Continuous g) :
    ContDiffOn ℝ 1 (fun p : ℝ × E ↦ ∫ v, f p.1 (p.2, v) • g v) (S ×ˢ univ) := by
  sorry

/-- The balance of mass. -/
theorem hasDerivAt_density_add_div_current {b : ℝ → E → E} {f : ℝ → E × E → ℝ} {S : Set ℝ}
    (hS : S.OrdConnected) (hS' : S.Nontrivial) (hf : IsPhaseTransportOn b f S) {t : ℝ}
    (ht : t ∈ S) (x : E) :
    HasDerivWithinAt (fun s ↦ ∫ v, f s (x, v))
      (-LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ∫ v, f t (y, v) • v) x).toLinearMap) S t := by
  sorry

/-- The balance of the component of the momentum in the direction `e`. -/
theorem hasDerivAt_current_add_div_stress {b : ℝ → E → E} {f : ℝ → E × E → ℝ} {S : Set ℝ}
    (hS : S.OrdConnected) (hS' : S.Nontrivial) (hf : IsPhaseTransportOn b f S) (e : E) {t : ℝ}
    (ht : t ∈ S) (x : E) :
    HasDerivWithinAt (fun s ↦ ∫ v, f s (x, v) * ⟪e, v⟫)
      (-LinearMap.trace ℝ E
          (fderiv ℝ (fun y ↦ ∫ v, (f t (y, v) * ⟪e, v⟫) • v) x).toLinearMap +
        (∫ v, f t (x, v)) * ⟪e, b t x⟫) S t := by
  sorry

/-! ### 2.3 Conservation laws -/

/-- Conservation of momentum for an odd force. -/
theorem integral_snd_vlasov (hF : LipschitzWith L F) (hodd : ∀ x, F (-x) = -F x)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ)
    (t : ℝ) : ∫ z, (Φ t z).2 ∂μ₀ = ∫ z, z.2 ∂μ₀ := by
  sorry

/-- The centre of mass moves uniformly. -/
theorem integral_fst_vlasov (hF : LipschitzWith L F) (hodd : ∀ x, F (-x) = -F x)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ)
    (t : ℝ) : ∫ z, (Φ t z).1 ∂μ₀ = ∫ z, z.1 ∂μ₀ + t • ∫ z, z.2 ∂μ₀ := by
  sorry

/-- The energy of a measure on phase space for the pair potential `W`. -/
def vlasovEnergy (W : E → ℝ) (μ : Measure (E × E)) : ℝ :=
  2⁻¹ * ∫ z, ‖z.2‖ ^ 2 ∂μ + 2⁻¹ * ∫ z, ∫ y, W (z.1 - y.1) ∂μ ∂μ

/-- Conservation of energy for the force of an even pair potential. -/
theorem vlasovEnergy_eq {W : E → ℝ} (hW : ∀ x, HasGradientAt W (-F x) x)
    (heven : ∀ x, W (-x) = W x) (hF : LipschitzWith L F) (hμ : TauCeti.HasFiniteMoment 2 μ₀)
    (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ) (t : ℝ) :
    vlasovEnergy W (μ₀.map (Φ t)) = vlasovEnergy W μ₀ := by
  sorry

/-- Conservation of the component of the angular momentum that belongs to a skew-adjoint map. -/
theorem integral_inner_skew_vlasov (hF : LipschitzWith L F) (hodd : ∀ x, F (-x) = -F x)
    {A : E →L[ℝ] E} (hA : ∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫) (hAF : ∀ x, ⟪A x, F x⟫ = 0)
    (hμ : TauCeti.HasFiniteMoment 2 μ₀) (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ)
    (t : ℝ) : ∫ z, ⟪A (Φ t z).1, (Φ t z).2⟫ ∂μ₀ = ∫ z, ⟪A z.1, z.2⟫ ∂μ₀ := by
  sorry

/-! ### 2.4 Stationary solutions -/

/-- A measure that is invariant under the flow `Ψ` of its own field at the initial time is
stationary. -/
theorem vlasovFlow_map_eq_of_invariant (hF : LipschitzWith L F)
    (hμ : TauCeti.HasFiniteMoment 1 μ₀) {Ψ : ℝ → E × E → E × E} (hΨ0 : ∀ z, Ψ 0 z = z)
    (hΨ : ∀ t z, HasDerivAt (Ψ · z) ((Ψ t z).2, pairForce F (μ₀.map Prod.fst) (Ψ t z).1) t)
    (hinv : ∀ t, μ₀.map (Ψ t) = μ₀) (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ) (t : ℝ) :
    μ₀.map (Φ t) = μ₀ := by
  sorry

/-- A density that is a function of the energy of a particle in its own potential is stationary. -/
theorem vlasovFlow_map_eq_of_energy {W : E → ℝ} (hW : ∀ x, HasGradientAt W (-F x) x)
    (heven : ∀ x, W (-x) = W x) (hF : LipschitzWith L F) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hμ : TauCeti.HasFiniteMoment 2 μ₀)
    (hμf : μ₀ = volume.withDensity
      fun z ↦ φ (2⁻¹ * ‖z.2‖ ^ 2 + ∫ y, W (z.1 - y.1) ∂μ₀))
    (hΦ : IsMeanFieldFlowOn (vlasovKernel F) μ₀ Φ univ) (t : ℝ) : μ₀.map (Φ t) = μ₀ := by
  sorry

end Vlasov

/-! ## Layer 3: the Coulomb force -/

/-- Three-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Coulomb kernel `x / (4π|x|³)`, with the value zero at `x = 0`. -/
def coulombKernel (x : E3) : E3 :=
  (4 * Real.pi * ‖x‖ ^ 3)⁻¹ • x

/-- The field of a charge or mass distribution on `ℝ³`. -/
def coulombField (ρ : Measure E3) (x : E3) : E3 :=
  ∫ y, coulombKernel (x - y) ∂ρ

/-- The field of a density, which may take both signs. -/
def densityField (ρ : E3 → ℝ) (x : E3) : E3 :=
  ∫ y, ρ y • coulombKernel (x - y)

/-- The measure on `ℝ³` with the density `ρ`. -/
def densityMeasure (ρ : E3 → ℝ) : Measure E3 :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)

/-- For a nonnegative density the field is that of the measure with this density. -/
theorem coulombField_densityMeasure {ρ : E3 → ℝ} (hρ : Integrable ρ) (h0 : ∀ x, 0 ≤ ρ x) :
    coulombField (densityMeasure ρ) = densityField ρ := by
  funext x
  rw [coulombField, densityMeasure, densityField,
    integral_withDensity_eq_integral_toReal_smul₀ hρ.aemeasurable.ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal, h0]

/-- The modulus of continuity `r (1 - log r)` for `r ≤ 1`, continued by the constant one. -/
def logModulus (r : ℝ) : ℝ :=
  if r ≤ 1 then r * (1 - Real.log r) else 1

/-- The Coulomb kernel is minus the gradient of the Newtonian kernel. -/
theorem hasGradientAt_newtonianKernel {x : E3} (hx : x ≠ 0) :
    HasGradientAt (TauCeti.newtonianKernel 3) (-coulombKernel x) x := by
  sorry

/-! ### 3.1 Bounds of the field -/

#check @TauCeti.newtonianKernel
#check @TauCeti.hasFDerivAt_newtonianKernel
#check @TauCeti.laplacian_newtonianKernel_convolution
#check @TauCeti.norm_fderiv_newtonianKernel_convolution_le
#check @TauCeti.norm_newtonianKernel_convolution_le
#check @MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg

/-- The uniform bound of the field by the norms of the density in `L¹` and `L^∞`. -/
theorem norm_coulombField_le {ρ : E3 → ℝ} {M : ℝ} (hρ : Integrable ρ) (hM : ∀ x, |ρ x| ≤ M)
    (x : E3) :
    ‖densityField ρ x‖ ≤ (3 / (4 * Real.pi) * ∫ y, |ρ y|) ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ) := by
  sorry

/-- The bound of the field with the norm in `L^{5/3}`. -/
theorem norm_coulombField_le_five_thirds :
    ∃ C : ℝ, ∀ (ρ : E3 → ℝ) (M : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ M) → ∀ x,
      ‖densityField ρ x‖ ≤
        C * (∫ y, |ρ y| ^ (5 / 3 : ℝ)) ^ (1 / 3 : ℝ) * M ^ (4 / 9 : ℝ) := by
  sorry

/-- The uniform bound of the Newtonian potential. -/
theorem newtonianConvolution_le :
    ∃ C : ℝ, ∀ ρ : E3 → ℝ, Integrable ρ → Integrable (fun x ↦ |ρ x| ^ (5 / 3 : ℝ)) → ∀ x,
      |∫ y, TauCeti.newtonianKernel 3 (x - y) * ρ y| ≤
        C * (∫ y, |ρ y|) ^ (1 / 6 : ℝ) * (∫ y, |ρ y| ^ (5 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
  sorry

/-- The energy of the field is the double integral with the Newtonian kernel. -/
theorem integral_normSq_coulombField {ρ : E3 → ℝ} {M : ℝ} (hρ : Integrable ρ)
    (hM : ∀ x, |ρ x| ≤ M) :
    Integrable (fun x ↦ ‖densityField ρ x‖ ^ 2) ∧
      ∫ x, ‖densityField ρ x‖ ^ 2 =
        ∫ x, ∫ y, TauCeti.newtonianKernel 3 (x - y) * ρ x * ρ y := by
  sorry

/-! ### 3.2 Modulus of continuity and regularity -/

#check @TauCeti.LogLipschitzWith
#check @HasCompactSupport.contDiff_convolution_right
#check @hasDerivAt_integral_of_dominated_loc_of_deriv_le

/-- The average of a difference of the kernel over a bounded density. -/
theorem lintegral_mul_norm_coulombKernel_sub_le :
    ∃ C : ℝ, ∀ (ρ : E3 → ℝ) (M : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ M) →
      ∀ a b : E3, ∫⁻ x, ENNReal.ofReal (|ρ x| * ‖coulombKernel (x - a) - coulombKernel (x - b)‖) ≤
        ENNReal.ofReal (C * ((∫ y, |ρ y|) + M) * logModulus ‖a - b‖) := by
  sorry

/-- The field of a bounded density has the modulus of continuity `logModulus`. In particular it is
log-Lipschitz. -/
theorem logLipschitzWith_coulombField :
    ∃ C : ℝ≥0, ∀ (ρ : E3 → ℝ) (M : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ M) →
      (∀ a b, ‖densityField ρ a - densityField ρ b‖ ≤
        C * ((∫ y, |ρ y|) + M) * logModulus ‖a - b‖) ∧
      TauCeti.LogLipschitzWith (C * ((∫ y, |ρ y|) + M).toNNReal) (densityField ρ) := by
  sorry

/-- The field of a density of class `C¹` with compact support is of class `C¹`, its divergence is
the density, and its derivative is symmetric. -/
theorem contDiff_coulombField {ρ : E3 → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) :
    ContDiff ℝ 1 (densityField ρ) ∧
      (∀ x, LinearMap.trace ℝ E3 (fderiv ℝ (densityField ρ) x).toLinearMap = ρ x) ∧
      ∀ x u w, ⟪fderiv ℝ (densityField ρ) x u, w⟫ = ⟪u, fderiv ℝ (densityField ρ) x w⟫ := by
  sorry

/-- The bound of the derivative of the field, with a radius `r` that may be chosen. -/
theorem norm_fderiv_coulombField_le :
    ∃ C : ℝ, ∀ (ρ : E3 → ℝ) (M M' : ℝ), ContDiff ℝ 1 ρ → HasCompactSupport ρ →
      (∀ x, |ρ x| ≤ M) → (∀ x, ‖fderiv ℝ ρ x‖ ≤ M') → ∀ r ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖fderiv ℝ (densityField ρ) x‖ ≤
        C * ((∫ y, |ρ y|) + M * (1 + Real.log r⁻¹) + r * M') := by
  sorry

/-! ### 3.3 Stability and uniqueness for bounded densities -/

#check @ConcaveOn.le_map_integral
#check @TauCeti.bihari
#check @TauCeti.IsContinuityEquation.intervalIntegral_integral_fderiv_eq_sub
#check @TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist_of_ne_top
#check @TauCeti.exists_isFlowOn_of_logLipschitzWith
#check @TauCeti.IsFlowOn.eqOn_of_logLipschitzWith
#check @TauCeti.lipschitzWith_normed_convolution_of_logLipschitzWith
#check @TauCeti.dist_normed_convolution_le_of_logLipschitzWith

/-- The kernel on phase space of the Vlasov–Poisson system with the coupling constant `γ`. -/
def vlasovPoissonKernel (γ : ℝ) : E3 × E3 → E3 × E3 → E3 × E3 :=
  vlasovKernel fun x ↦ γ • coulombKernel x

/-- **Stability for bounded densities**, in the Wasserstein distance `W₁`. -/
theorem exists_wassersteinEDist_le_of_density_le (γ : ℝ) (M : ℝ≥0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (T : ℝ) (μ₀ ν₀ : Measure (E3 × E3)) (Φ Ψ : ℝ → E3 × E3 → E3 × E3),
      IsProbabilityMeasure μ₀ → IsProbabilityMeasure ν₀ →
      IsMeanFieldFlowOn (vlasovPoissonKernel γ) μ₀ Φ (Icc 0 T) →
      IsMeanFieldFlowOn (vlasovPoissonKernel γ) ν₀ Ψ (Icc 0 T) →
      (∀ t ∈ Icc 0 T, (μ₀.map (Φ t)).map Prod.fst ≤ (M : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc 0 T, (ν₀.map (Ψ t)).map Prod.fst ≤ (M : ℝ≥0∞) • volume) →
      ∀ t ∈ Icc 0 T,
        TauCeti.wassersteinEDist 1 μ₀ ν₀ ≤ ENNReal.ofReal (Real.exp (1 - Real.exp (A * t))) →
        TauCeti.wassersteinEDist 1 (μ₀.map (Φ t)) (ν₀.map (Ψ t)) ≤
          ENNReal.ofReal (Real.exp (1 - Real.exp (-(A * t)))) *
            TauCeti.wassersteinEDist 1 μ₀ ν₀ ^ Real.exp (-(A * t)) := by
  sorry

/-- Uniqueness of the flow with a bounded density. -/
theorem IsMeanFieldFlowOn.eqOn_of_density_le {γ T : ℝ} {M : ℝ≥0} {μ₀ : Measure (E3 × E3)}
    [IsProbabilityMeasure μ₀] {Φ Ψ : ℝ → E3 × E3 → E3 × E3}
    (hΦ : IsMeanFieldFlowOn (vlasovPoissonKernel γ) μ₀ Φ (Icc 0 T))
    (hΨ : IsMeanFieldFlowOn (vlasovPoissonKernel γ) μ₀ Ψ (Icc 0 T))
    (hΦM : ∀ t ∈ Icc 0 T, (μ₀.map (Φ t)).map Prod.fst ≤ (M : ℝ≥0∞) • volume)
    (hΨM : ∀ t ∈ Icc 0 T, (μ₀.map (Ψ t)).map Prod.fst ≤ (M : ℝ≥0∞) • volume) :
    EqOn Φ Ψ (Icc 0 T) := by
  sorry

/-- A weak solution with a bounded density is the image of its initial value under a flow. -/
theorem IsContinuityEquation.eq_map_of_density_le {γ T : ℝ} (hT : 0 ≤ T) {M : ℝ≥0}
    {μ : ℝ → ProbabilityMeasure (E3 × E3)} (hcont : ContinuousOn μ (Icc 0 T))
    (hM : ∀ t ∈ Icc 0 T, (μ t : Measure (E3 × E3)).map Prod.fst ≤ (M : ℝ≥0∞) • volume)
    (hμ : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure (E3 × E3)))
      (fun t ↦ meanFieldVelocity (vlasovPoissonKernel γ) (μ t)) 0 T) :
    ∃ Φ, IsMeanFieldFlowOn (vlasovPoissonKernel γ) (μ 0 : Measure (E3 × E3)) Φ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (μ t : Measure (E3 × E3)) = (μ 0 : Measure (E3 × E3)).map (Φ t) := by
  sorry

/-! ### 3.4 Classical solutions on a short time -/

/-- The spatial density of a function on phase space. -/
def spatialDensity (g : E3 × E3 → ℝ) (x : E3) : ℝ :=
  ∫ v, g (x, v)

/-- The force `γ 𝓔[ρ]` that belongs to a density on phase space. -/
def selfForce (γ : ℝ) (g : E3 × E3 → ℝ) (x : E3) : E3 :=
  γ • densityField (spatialDensity g) x

/-- `f` is a classical solution of the Vlasov–Poisson system on the interval `S`: it is nonnegative,
of class `C¹`, its support is bounded locally uniformly in time, and it satisfies the equation. -/
structure IsVlasovPoissonSolutionOn (γ : ℝ) (f : ℝ → E3 × E3 → ℝ) (S : Set ℝ) : Prop where
  nonneg : ∀ t ∈ S, ∀ z, 0 ≤ f t z
  contDiffOn : ContDiffOn ℝ 1 (uncurry f) (S ×ˢ univ)
  support_subset : ∀ J ⊆ S, IsCompact J → ∃ B : ℝ, ∀ t ∈ J, ∀ z, f t z ≠ 0 → ‖z‖ ≤ B
  vlasov : ∀ t ∈ S, ∀ z : E3 × E3,
    derivWithin (f · z) S t + fderiv ℝ (f t) z (z.2, selfForce γ (f t) z.1) = 0

/-- The supremum of the speeds on the support of `f`, for the times in `[0, t]`. -/
def velocityRadius (f : ℝ → E3 × E3 → ℝ) (t : ℝ) : ℝ :=
  sSup {r | ∃ s ∈ Icc 0 t, ∃ z ∈ tsupport (f s), r = ‖z.2‖}

/-- Initial data: nonnegative, of class `C¹`, with compact support. -/
structure IsInitialDatum (f₀ : E3 × E3 → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ f₀ z
  contDiff : ContDiff ℝ 1 f₀
  hasCompactSupport : HasCompactSupport f₀

variable {γ : ℝ} {f g : ℝ → E3 × E3 → ℝ} {f₀ : E3 × E3 → ℝ}

/-- A classical solution is constant along a volume-preserving flow of its own field. -/
theorem IsVlasovPoissonSolutionOn.eq_comp_flow {S : Set ℝ} (hS : S.OrdConnected)
    (hS' : S.Nontrivial) (h0 : 0 ∈ S) (hf : IsVlasovPoissonSolutionOn γ f S) :
    ∃ Φ : ℝ → E3 × E3 → E3 × E3, (∀ z, Φ 0 z = z) ∧ ContDiffOn ℝ 1 (uncurry Φ) (S ×ˢ univ) ∧
      ∀ t ∈ S, MeasurePreserving (Φ t) ∧ ∀ z, f t (Φ t z) = f 0 z ∧
        HasDerivWithinAt (Φ · z) ((Φ t z).2, selfForce γ (f t) (Φ t z).1) S t := by
  sorry

/-- Existence on a time interval whose length depends on bounds of the data. -/
theorem exists_isVlasovPoissonSolutionOn (γ q M P₀ : ℝ) :
    ∃ T > 0, ∀ f₀, IsInitialDatum f₀ → ∫ z, f₀ z ≤ q → (∀ z, f₀ z ≤ M) →
      (∀ z, f₀ z ≠ 0 → ‖z.2‖ ≤ P₀) →
      ∃ f, f 0 = f₀ ∧ IsVlasovPoissonSolutionOn γ f (Icc 0 T) := by
  sorry

/-- Uniqueness of classical solutions. -/
theorem IsVlasovPoissonSolutionOn.eqOn {S : Set ℝ} (hS : S.OrdConnected) (hS' : S.Nontrivial)
    (h0 : 0 ∈ S) (hf : IsVlasovPoissonSolutionOn γ f S) (hg : IsVlasovPoissonSolutionOn γ g S)
    (hfg : f 0 = g 0) : EqOn f g S := by
  sorry

/-- Continuation: a bound of the velocities on bounded time intervals gives a solution for all
times. -/
theorem exists_isVlasovPoissonSolutionOn_Ici (hf₀ : IsInitialDatum f₀)
    (hB : ∀ T > 0, ∃ B, ∀ T' ∈ Ioc 0 T, ∀ f, f 0 = f₀ →
      IsVlasovPoissonSolutionOn γ f (Icc 0 T') → velocityRadius f T' ≤ B) :
    ∃ f, f 0 = f₀ ∧ IsVlasovPoissonSolutionOn γ f (Ici 0) := by
  sorry

/-! ### 3.5 Conserved quantities -/

/-- The energy of a density on phase space. -/
def vlasovPoissonEnergy (γ : ℝ) (g : E3 × E3 → ℝ) : ℝ :=
  2⁻¹ * ∫ z, ‖z.2‖ ^ 2 * g z +
    γ / 2 * ∫ x, ‖densityField (spatialDensity g) x‖ ^ 2

/-- Conservation of energy. -/
theorem IsVlasovPoissonSolutionOn.energy_eq {S : Set ℝ} (hS : S.OrdConnected)
    (hS' : S.Nontrivial) (h0 : 0 ∈ S) (hf : IsVlasovPoissonSolutionOn γ f S) {t : ℝ}
    (ht : t ∈ S) : vlasovPoissonEnergy γ (f t) = vlasovPoissonEnergy γ (f 0) := by
  sorry

/-- Conservation of the integrals of functions of the density. -/
theorem IsVlasovPoissonSolutionOn.lintegral_comp {S : Set ℝ} (hS : S.OrdConnected)
    (hS' : S.Nontrivial) (h0 : 0 ∈ S) (hf : IsVlasovPoissonSolutionOn γ f S) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) {t : ℝ} (ht : t ∈ S) : ∫⁻ z, G (f t z) = ∫⁻ z, G (f 0 z) := by
  sorry

/-- Conservation of momentum. -/
theorem IsVlasovPoissonSolutionOn.momentum_eq {S : Set ℝ} (hS : S.OrdConnected)
    (hS' : S.Nontrivial) (h0 : 0 ∈ S) (hf : IsVlasovPoissonSolutionOn γ f S) {t : ℝ}
    (ht : t ∈ S) : ∫ z, f t z • z.2 = ∫ z, f 0 z • z.2 := by
  sorry

/-- The centre of mass moves uniformly. -/
theorem IsVlasovPoissonSolutionOn.firstMoment_eq {S : Set ℝ} (hS : S.OrdConnected)
    (hS' : S.Nontrivial) (h0 : 0 ∈ S) (hf : IsVlasovPoissonSolutionOn γ f S) {t : ℝ}
    (ht : t ∈ S) : ∫ z, f t z • z.1 = ∫ z, f 0 z • z.1 + t • ∫ z, f 0 z • z.2 := by
  sorry

/-- Conservation of angular momentum. -/
theorem IsVlasovPoissonSolutionOn.angularMomentum_eq {S : Set ℝ} (hS : S.OrdConnected)
    (hS' : S.Nontrivial) (h0 : 0 ∈ S) (hf : IsVlasovPoissonSolutionOn γ f S)
    {A : E3 →L[ℝ] E3} (hA : ∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫) {t : ℝ} (ht : t ∈ S) :
    ∫ z, f t z * ⟪A z.1, z.2⟫ = ∫ z, f 0 z * ⟪A z.1, z.2⟫ := by
  sorry

/-! ## Layer 4: global classical solutions -/

/-! ### 4.1 Bounds from the energy -/

/-- Interpolation between the bound of a density on phase space and its kinetic energy. -/
theorem lintegral_density_rpow_le {h : E3 × E3 → ℝ≥0∞} (hh : Measurable h) {M : ℝ≥0}
    (hM : ∀ z, h z ≤ M) :
    (∫⁻ x, (∫⁻ v, h (x, v)) ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) ≤
      ENNReal.ofReal (4 * Real.pi / 3 * (4 * Real.pi / 5) ^ (-(3 / 5) : ℝ)) *
        (M : ℝ≥0∞) ^ (2 / 5 : ℝ) * (∫⁻ z, ‖z.2‖ₑ ^ 2 * h z) ^ (3 / 5 : ℝ) := by
  sorry

/-- The kinetic energy and the norm of the density in `L^{5/3}` are bounded uniformly in time, for
both signs of the force. -/
theorem IsVlasovPoissonSolutionOn.kineticEnergy_le (γ : ℝ) (hf₀ : IsInitialDatum f₀) :
    ∃ C, ∀ T > 0, ∀ f, f 0 = f₀ → IsVlasovPoissonSolutionOn γ f (Ico 0 T) →
      ∀ t ∈ Ico 0 T, ∫ z, ‖z.2‖ ^ 2 * f t z ≤ C ∧
        (∫ x, spatialDensity (f t) x ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) ≤ C := by
  sorry

/-- The force is bounded by the power `4/3` of the largest velocity. -/
theorem IsVlasovPoissonSolutionOn.norm_force_le (γ : ℝ) (hf₀ : IsInitialDatum f₀) :
    ∃ C, ∀ T > 0, ∀ f, f 0 = f₀ → IsVlasovPoissonSolutionOn γ f (Ico 0 T) →
      ∀ t ∈ Ico 0 T, ∀ x,
        ‖selfForce γ (f t) x‖ ≤ C * max 1 (velocityRadius f t) ^ (4 / 3 : ℝ) := by
  sorry

/-! ### 4.2 The change of the velocity on a short interval -/

/-- The integral of the force along a trajectory, by the division of phase space into three
regions. -/
theorem IsVlasovPoissonSolutionOn.integral_norm_force_le (γ : ℝ) (hf₀ : IsInitialDatum f₀) :
    ∃ C, ∃ c > 0, ∀ T > 0, ∀ f, f 0 = f₀ → IsVlasovPoissonSolutionOn γ f (Ico 0 T) →
      ∀ ζ : ℝ → E3 × E3, f₀ (ζ 0) ≠ 0 →
        (∀ s ∈ Ico 0 T, HasDerivWithinAt ζ ((ζ s).2, selfForce γ (f s) (ζ s).1) (Ico 0 T) s) →
      ∀ t ∈ Ioo 0 T, ∀ p ∈ Icc 1 (max 1 (velocityRadius f t)), ∀ r > 0, ∀ Δ > 0, Δ ≤ t →
        Δ ≤ c * p * max 1 (velocityRadius f t) ^ (-(4 / 3) : ℝ) →
        ∫ s in (t - Δ)..t, ‖selfForce γ (f s) (ζ s).1‖ ≤
          C * (p ^ (4 / 3 : ℝ) + r * (1 + Real.log (max 1 (velocityRadius f t) / p)) +
            (r * Δ)⁻¹) * Δ := by
  sorry

/-! ### 4.3 Global existence -/

/-- The velocities grow at most like a power of the time. -/
theorem IsVlasovPoissonSolutionOn.velocityRadius_le (γ : ℝ) (hf₀ : IsInitialDatum f₀) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C, ∀ T > 0, ∀ f, f 0 = f₀ → IsVlasovPoissonSolutionOn γ f (Ico 0 T) →
      ∀ t ∈ Ico 0 T, velocityRadius f t ≤ C * (1 + t) ^ (33 / 17 + δ) := by
  sorry

/-- **Global classical solutions of the Vlasov–Poisson system**, for both signs of the force:
existence and uniqueness on `ℝ`, and uniqueness on `[0, ∞)`. -/
theorem existsUnique_isVlasovPoissonSolutionOn (γ : ℝ) (hf₀ : IsInitialDatum f₀) :
    ∃ f, (f 0 = f₀ ∧ IsVlasovPoissonSolutionOn γ f univ) ∧
      (∀ g, g 0 = f₀ → IsVlasovPoissonSolutionOn γ g univ → g = f) ∧
      ∀ g, g 0 = f₀ → IsVlasovPoissonSolutionOn γ g (Ici 0) → EqOn g f (Ici 0) := by
  sorry

/-! ## Layer 5: particle approximation of the Vlasov–Poisson system -/

/-! ### 5.1 The softened force -/

/-- The Coulomb kernel, softened at the length `ε`. -/
def softenedCoulombKernel (ε : ℝ) (x : E3) : E3 :=
  (4 * Real.pi * (‖x‖ ^ 2 + ε ^ 2) ^ (3 / 2 : ℝ))⁻¹ • x

/-- The softened kernel is odd. -/
theorem softenedCoulombKernel_neg (ε : ℝ) (x : E3) :
    softenedCoulombKernel ε (-x) = -softenedCoulombKernel ε x := by
  simp [softenedCoulombKernel]

/-- The softened kernel is smooth. -/
theorem contDiff_softenedCoulombKernel {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (softenedCoulombKernel ε) := by
  have h (x : E3) : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  refine ContDiff.smul (ContDiff.inv (contDiff_const.mul
    (((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun x ↦ (h x).ne')) fun x ↦ ?_)
    contDiff_id
  exact mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) (Real.rpow_pos_of_pos (h x) _).ne'

/-- The Lipschitz constant of the softened kernel. -/
theorem lipschitzWith_softenedCoulombKernel {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (4 * Real.pi * ε ^ 3)⁻¹.toNNReal (softenedCoulombKernel ε) := by
  sorry

/-- The error that the softening makes in the field. -/
theorem norm_softenedField_sub_le {ε : ℝ} (hε : 0 < ε) {ρ : E3 → ℝ} {M : ℝ}
    (hρ : Integrable ρ) (h0 : ∀ x, 0 ≤ ρ x) (hM : ∀ x, ρ x ≤ M) (x : E3) :
    ‖pairForce (softenedCoulombKernel ε) (densityMeasure ρ) x - densityField ρ x‖ ≤
      2 * ε * M := by
  sorry

/-- The kernel on phase space for the softened force. -/
def softenedKernel (γ ε : ℝ) : E3 × E3 → E3 × E3 → E3 × E3 :=
  vlasovKernel fun x ↦ γ • softenedCoulombKernel ε x

/-! ### 5.2 Removal of the softening -/

/-- The measure on phase space with the density `f₀`. -/
def phaseMeasure (f₀ : E3 × E3 → ℝ) : Measure (E3 × E3) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (f₀ z)

/-- The flow with the softened force converges to the flow of the Vlasov–Poisson system, uniformly
on phase space and hence in the Wasserstein distance, with a power of the length as a rate. -/
theorem exists_norm_softenedFlow_sub_le (γ : ℝ) (hf₀ : IsInitialDatum f₀) (h1 : ∫ z, f₀ z = 1)
    {Φ : ℝ → E3 × E3 → E3 × E3}
    (hΦ : IsMeanFieldFlowOn (vlasovPoissonKernel γ) (phaseMeasure f₀) Φ (Ici 0))
    (hM : ∀ T, ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T,
      ((phaseMeasure f₀).map (Φ t)).map Prod.fst ≤ (M : ℝ≥0∞) • volume) {T : ℝ} (hT : 0 < T) :
    ∃ C, ∃ ε₀ > 0, ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc 0 ε₀, ∀ Ψ : ℝ → E3 × E3 → E3 × E3,
      IsMeanFieldFlowOn (softenedKernel γ ε) (phaseMeasure f₀) Ψ univ →
        ∀ t ∈ Icc 0 T, (∀ z, ‖Ψ t z - Φ t z‖ ≤ C * ε ^ θ) ∧
          TauCeti.wassersteinEDist 1 ((phaseMeasure f₀).map (Ψ t)) ((phaseMeasure f₀).map (Φ t)) ≤
            ENNReal.ofReal (C * ε ^ θ) := by
  sorry

/-! ### 5.3 The limit of large particle number -/

/-- The distance of the softened particle system to the solution. -/
theorem wassersteinEDist_softenedParticle_le (γ : ℝ) (hf₀ : IsInitialDatum f₀)
    (h1 : ∫ z, f₀ z = 1) {f : ℝ → E3 × E3 → ℝ} (hf0 : f 0 = f₀)
    (hf : IsVlasovPoissonSolutionOn γ f (Ici 0)) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, ∃ ε₀ > 0, ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc 0 ε₀, ∀ (N : ℕ)
      (z : ℝ → Fin (N + 1) → E3 × E3), IsParticleSolutionOn (softenedKernel γ ε) z univ →
      ∀ t ∈ Icc 0 T, TauCeti.wassersteinEDist 1
          (empiricalMeasureOfFintype (z t) : Measure (E3 × E3)) (phaseMeasure (f t)) ≤
        ENNReal.ofReal (Real.exp ((max 1 (|γ| / (4 * Real.pi * ε ^ 3)) +
            |γ| / (4 * Real.pi * ε ^ 3)) * t)) * TauCeti.wassersteinEDist 1
          (empiricalMeasureOfFintype (z 0) : Measure (E3 × E3)) (phaseMeasure f₀) +
        ENNReal.ofReal (C * ε ^ θ) := by
  sorry

/-- **Particle approximation of the Vlasov–Poisson system.** The empirical measures of the softened
particle systems converge to the solution, if the softening length tends to zero slowly compared to
the distance `w N` of the initial values. -/
theorem tendsto_wassersteinEDist_softenedParticle (γ : ℝ) (hf₀ : IsInitialDatum f₀)
    (h1 : ∫ z, f₀ z = 1) {f : ℝ → E3 × E3 → ℝ} (hf0 : f 0 = f₀)
    (hf : IsVlasovPoissonSolutionOn γ f (Ici 0)) {ε : ℕ → ℝ} (hε : ∀ N, 0 < ε N)
    (hε0 : Tendsto ε atTop (𝓝 0)) {z : (N : ℕ) → ℝ → Fin (N + 1) → E3 × E3}
    (hz : ∀ N, IsParticleSolutionOn (softenedKernel γ (ε N)) (z N) univ) {w : ℕ → ℝ}
    (hw : ∀ N, TauCeti.wassersteinEDist 1
      (empiricalMeasureOfFintype (z N 0) : Measure (E3 × E3)) (phaseMeasure f₀) =
        ENNReal.ofReal (w N)) (hw0 : Tendsto w atTop (𝓝 0))
    (hwε : Tendsto (fun N ↦ ε N ^ 3 * Real.log (w N)⁻¹) atTop atTop) (T : ℝ) :
    Tendsto (fun N ↦ ⨆ t ∈ Icc 0 T, TauCeti.wassersteinEDist 1
      (empiricalMeasureOfFintype (z N t) : Measure (E3 × E3)) (phaseMeasure (f t)))
      atTop (𝓝 0) := by
  sorry

/-- Propagation of chaos for the softened particle systems, with a sequence of lengths that depends
on the initial density only. -/
theorem exists_tendsto_marginal_softenedParticle (γ : ℝ) (hf₀ : IsInitialDatum f₀)
    (h1 : ∫ z, f₀ z = 1) {f : ℝ → E3 × E3 → ℝ} (hf0 : f 0 = f₀)
    (hf : IsVlasovPoissonSolutionOn γ f (Ici 0)) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → E3 × E3),
      iIndepFun Y P → (∀ i, HasLaw (Y i) (phaseMeasure f₀) P) →
      ∀ z : (N : ℕ) → Ω → ℝ → Fin (N + 1) → E3 × E3,
      (∀ N ω, IsParticleSolutionOn (softenedKernel γ (ε N)) (z N ω) univ) →
      (∀ N ω i, z N ω 0 i = Y i ω) → ∀ t ≥ 0, ∀ (k : ℕ)
      (h : BoundedContinuousFunction (Fin k → E3 × E3) ℝ),
      Tendsto (fun N ↦ ∫ ω, h (fun i ↦ z (N + k) ω t (Fin.castLE (by omega) i)) ∂P) atTop
        (𝓝 (∫ y, h y ∂Measure.pi fun _ : Fin k ↦ phaseMeasure (f t))) := by
  sorry

end TauCetiRoadmap.VlasovPoissonAndMeanFieldLimits
