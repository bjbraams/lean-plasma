import Mathlib

/-!
Suggested statements for the roadmap `HermiteExpansionsInPolarCoordinates`.
The roadmap is `README.md`; this file fixes the form of its main statements.
-/

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped ENNReal FourierTransform Matrix

noncomputable section

namespace TauCetiRoadmap.HermiteExpansionsInPolarCoordinates

/-! ## Definitions of Tau Ceti, copied -/

section Copied

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- Tau Ceti `MvPolynomial.laplacian`. -/
def laplacian : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

variable (σ R) in
/-- Tau Ceti `MvPolynomial.normSq`. -/
def normSq : MvPolynomial σ R :=
  ∑ i, X i ^ 2

variable (σ R) in
/-- Tau Ceti `MvPolynomial.harmonicSubmodule`. -/
def harmonicSubmodule (d : ℕ) : Submodule R (MvPolynomial σ R) :=
  homogeneousSubmodule σ R d ⊓ LinearMap.ker laplacian

/-- Tau Ceti `Polynomial.laguerre`. -/
def laguerre {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1),
    ((-1 : R) ^ k * (((1 : ℚ) / ((n - k).factorial * k.factorial)) •
      (ascPochhammer R (n - k)).smeval (α + k + 1))) • Polynomial.X ^ k

end Copied

/-! ## Layer 1: the heat operator on polynomials -/

section Algebra

variable {σ τ R : Type*} [Fintype σ] [Fintype τ] [CommRing R] [Algebra ℚ R]

/-- The operator `exp (t Δ)` on polynomials. The sum is finite, since `Δ` lowers the degree. -/
def heatMap (t : R) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ k ∈ Finset.range (p.totalDegree + 1),
    (((1 : ℚ) / k.factorial) • t ^ k) • (laplacian ^ k) p

/-- The Hermite map `exp (-Δ / 2)`. -/
def hermiteMap (p : MvPolynomial σ R) : MvPolynomial σ R :=
  heatMap (algebraMap ℚ R (-1 / 2)) p

/-- §1.1. The group law. -/
theorem heatMap_heatMap (s t : R) (p : MvPolynomial σ R) :
    heatMap s (heatMap t p) = heatMap (s + t) p := by
  sorry

/-- §1.1. Monomials go to products of Hermite polynomials. -/
theorem hermiteMap_prod_X_pow (α : σ → ℕ) :
    hermiteMap (∏ i, X i ^ α i : MvPolynomial σ R) =
      ∏ i, Polynomial.aeval (X i) (Polynomial.hermite (α i)) := by
  sorry

/-- §1.1. Matrices with orthonormal rows commute with the Hermite map. -/
theorem hermiteMap_aeval_of_mul_transpose_eq_one [DecidableEq σ] (A : Matrix σ τ R)
    (hA : A * Aᵀ = 1) (p : MvPolynomial σ R) :
    hermiteMap (aeval (fun i => ∑ j, C (A i j) * X j : σ → MvPolynomial τ R) p) =
      aeval (fun i => ∑ j, C (A i j) * X j : σ → MvPolynomial τ R) (hermiteMap p) := by
  sorry

/-- The Fischer pairing `p(∂) q` at the origin. -/
def fischer (p q : MvPolynomial σ R) : R :=
  ∑ m ∈ p.support, p.coeff m * q.coeff m * ((∏ i, (m i).factorial : ℕ) : R)

/-- §1.2. Multiplication by `r²` is adjoint to the Laplacian. -/
theorem fischer_normSq_mul (p q : MvPolynomial σ R) :
    fischer (normSq σ R * p) q = fischer p (laplacian q) := by
  sorry

/-- §1.3. The Hermite map of `r^(2n) h` for a harmonic polynomial `h`. -/
theorem hermiteMap_normSq_pow_mul (n l : ℕ) {h : MvPolynomial σ R}
    (hh : h ∈ harmonicSubmodule σ R l) :
    hermiteMap (normSq σ R ^ n * h) =
      C ((-2) ^ n * (n.factorial : R)) *
        (Polynomial.aeval (C (algebraMap ℚ R (1 / 2)) * normSq σ R)
          (laguerre (algebraMap ℚ R (l + (Fintype.card σ : ℚ) / 2 - 1)) n) * h) := by
  sorry

/-- §1.4. The radial Laguerre polynomial as a sum of products of Hermite polynomials. -/
theorem laguerre_normSq_eq_sum_hermite [DecidableEq σ] (n : ℕ) :
    C ((-2) ^ n) * Polynomial.aeval (C (algebraMap ℚ R (1 / 2)) * normSq σ R)
        (laguerre (algebraMap ℚ R ((Fintype.card σ : ℚ) / 2 - 1)) n) =
      ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset σ) n,
        ∏ i, C (algebraMap ℚ R (1 / (β i).factorial)) *
          Polynomial.aeval (X i) (Polynomial.hermite (2 * β i)) := by
  sorry

end Algebra

/-! ## Layer 2: polar bases of the Gaussian `L²` -/

section Gaussian

variable {σ : Type*} [Fintype σ]

/-- The function `L_n^{(l + d/2 - 1)}(|x|²/2) h(x)`. -/
def laguerreHarmonic (n l : ℕ) (h : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) : ℝ :=
  (laguerre ((l : ℝ) + Fintype.card σ / 2 - 1) n).eval (‖x‖ ^ 2 / 2) * eval x.ofLp h

/-- §1.2. The heat operator as a Gaussian average. -/
theorem integral_eval_add_stdGaussian (p : MvPolynomial σ ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ σ) :
    ∫ y, eval (x + √(2 * t) • y).ofLp p ∂stdGaussian (EuclideanSpace ℝ σ) =
      eval x.ofLp (heatMap t p) := by
  sorry

/-- §1.2. The Hermite map is isometric from the Fischer pairing to the Gaussian `L²`. -/
theorem integral_hermiteMap_mul_hermiteMap (p q : MvPolynomial σ ℝ) :
    ∫ x, eval x.ofLp (hermiteMap p) * eval x.ofLp (hermiteMap q)
      ∂stdGaussian (EuclideanSpace ℝ σ) = fischer p q := by
  sorry

/-- §2.1. Orthogonality and norms, with the mean over the unit sphere. -/
theorem integral_laguerreHarmonic_mul [Nonempty σ] (n m l l' : ℕ) {h h' : MvPolynomial σ ℝ}
    (hh : h ∈ harmonicSubmodule σ ℝ l) (hh' : h' ∈ harmonicSubmodule σ ℝ l') :
    ∫ x, laguerreHarmonic n l h x * laguerreHarmonic m l' h' x
        ∂stdGaussian (EuclideanSpace ℝ σ) =
      if n = m ∧ l = l' then
        2 ^ l * Real.Gamma (n + l + Fintype.card σ / 2) /
            (n.factorial * Real.Gamma (Fintype.card σ / 2)) *
          ⨍ y : Metric.sphere (0 : EuclideanSpace ℝ σ) 1,
            eval y.1.ofLp h * eval y.1.ofLp h' ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere
      else 0 := by
  sorry

/-- §2.2. The polar Hilbert basis. -/
theorem exists_hilbertBasis_laguerreHarmonic (𝕜 : Type*) [RCLike 𝕜] [Nonempty σ] {κ : ℕ → Type*}
    (b : ∀ l, Module.Basis (κ l) ℝ (harmonicSubmodule σ ℝ l))
    (hb : ∀ l i j, ⨍ y : Metric.sphere (0 : EuclideanSpace ℝ σ) 1,
      eval y.1.ofLp (b l i : MvPolynomial σ ℝ) * eval y.1.ofLp (b l j : MvPolynomial σ ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere =
      Set.indicator {i} (fun _ => (1 : ℝ)) j) :
    ∃ B : HilbertBasis (ℕ × Σ l, κ l) 𝕜 (Lp 𝕜 2 (stdGaussian (EuclideanSpace ℝ σ))),
      ∀ n l i, B (n, ⟨l, i⟩) =ᵐ[stdGaussian (EuclideanSpace ℝ σ)] fun x =>
        ((√(n.factorial * Real.Gamma (Fintype.card σ / 2) /
            (2 ^ l * Real.Gamma (n + l + Fintype.card σ / 2))) *
          laguerreHarmonic n l (b l i) x : ℝ) : 𝕜) := by
  sorry

end Gaussian

/-! ## Layer 3: operators diagonal in the polar basis -/

section Operators

variable {σ : Type*} [Fintype σ]

/-- The Euler operator `x · ∇` on polynomials. -/
def euler {R : Type*} [CommRing R] (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i, X i * pderiv i p

/-- The operator `r² Δ - (x · ∇)² - (d - 2) x · ∇`, the Laplacian of the sphere on angles. -/
def angularLaplacian {R : Type*} [CommRing R] (p : MvPolynomial σ R) : MvPolynomial σ R :=
  normSq σ R * laplacian p - euler (euler p) - C ((Fintype.card σ : R) - 2) * euler p

/-- §3.1. The joint eigenspaces of the number operator and the angular Laplacian. -/
theorem eigen_iff_exists_laguerre_mul_harmonic [Nonempty σ] (n l : ℕ) (p : MvPolynomial σ ℝ) :
    (euler p - laplacian p = C ((2 * n + l : ℕ) : ℝ) * p ∧
        angularLaplacian p = -C ((l : ℝ) * (l + Fintype.card σ - 2)) * p) ↔
      ∃ h ∈ harmonicSubmodule σ ℝ l, p =
        Polynomial.aeval (C (1 / 2 : ℝ) * normSq σ ℝ)
          (laguerre ((l : ℝ) + Fintype.card σ / 2 - 1) n) * h := by
  sorry

/-- §3.2. The exponential moments of a Hermite polynomial. -/
theorem integral_hermiteMap_mul_cexp {k : ℕ} {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous k)
    (ξ : EuclideanSpace ℝ σ) :
    ∫ x, (eval x.ofLp (hermiteMap p) : ℂ) * Complex.exp (-(inner ℝ ξ x : ℂ) * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ σ) =
      (-Complex.I) ^ k * (eval ξ.ofLp p : ℂ) * Complex.exp (-(‖ξ‖ : ℂ) ^ 2 / 2) := by
  sorry

/-- §3.2. The polar Hermite functions are eigenfunctions of the Fourier transform. -/
theorem fourier_laguerre_mul_harmonic (n l : ℕ) {h : MvPolynomial σ ℝ}
    (hh : h ∈ harmonicSubmodule σ ℝ l) (ξ : EuclideanSpace ℝ σ) :
    𝓕 (fun x : EuclideanSpace ℝ σ =>
        (((laguerre ((l : ℝ) + Fintype.card σ / 2 - 1) n).eval (2 * Real.pi * ‖x‖ ^ 2) *
          eval x.ofLp h * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) ξ =
      (-Complex.I) ^ (2 * n + l) *
        (((laguerre ((l : ℝ) + Fintype.card σ / 2 - 1) n).eval (2 * Real.pi * ‖ξ‖ ^ 2) *
          eval ξ.ofLp h * Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  sorry

/-- §3.3. The generating function of the Laguerre polynomials. -/
theorem hasSum_laguerre_mul_pow {a r x : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => (laguerre a n).eval x * r ^ n)
      ((1 - r) ^ (-a - 1) * Real.exp (-x * r / (1 - r))) := by
  sorry

/-- §3.3. The Hille–Hardy formula, with the series of the modified Bessel function written out. -/
theorem hasSum_hilleHardy {a r x y : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => (n.factorial : ℝ) / Real.Gamma (n + a + 1) *
        (laguerre a n).eval x * (laguerre a n).eval y * r ^ n)
      ((1 - r) ^ (-a - 1) * Real.exp (-(x + y) * r / (1 - r)) *
        ∑' m : ℕ, (x * y * r / (1 - r) ^ 2) ^ m /
          ((m.factorial : ℝ) * Real.Gamma (m + a + 1))) := by
  sorry

end Operators

/-! ## Layer 4: two Gaussian vectors -/

section Two

variable {σ : Type*} [Fintype σ]

/-- The coefficient of `x^j y^(m+n-j)` in `(c x + s y)^m (-s x + c y)^n`. -/
def rotationBracket (c s : ℝ) (m n j : ℕ) : ℝ :=
  ((Polynomial.C c * Polynomial.X + Polynomial.C s) ^ m *
    (-Polynomial.C s * Polynomial.X + Polynomial.C c) ^ n).coeff j

/-- §4.1. The product of two Hermite polynomials in rotated variables. -/
theorem hermite_mul_hermite_rotation {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (m n : ℕ) (x y : ℝ) :
    Polynomial.aeval (c * x + s * y) (Polynomial.hermite m) *
        Polynomial.aeval (-s * x + c * y) (Polynomial.hermite n) =
      ∑ j ∈ Finset.range (m + n + 1), rotationBracket c s m n j *
        Polynomial.aeval x (Polynomial.hermite j) *
        Polynomial.aeval y (Polynomial.hermite (m + n - j)) := by
  sorry

/-- §4.1. The brackets of a fixed total degree form an orthogonal matrix, after normalization. -/
theorem sum_rotationBracket_mul {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {N m m' : ℕ} (hm : m ≤ N)
    (hm' : m' ≤ N) :
    ∑ j ∈ Finset.range (N + 1), (j.factorial * (N - j).factorial : ℝ) *
        rotationBracket c s m (N - m) j * rotationBracket c s m' (N - m') j =
      if m = m' then (m.factorial * (N - m).factorial : ℝ) else 0 := by
  sorry

/-- §4.2. A function of the difference, integrated against two Hermite polynomials. -/
theorem integral_comp_sub_mul_hermiteMap {j k : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous j) (hq : q.IsHomogeneous k) {F : EuclideanSpace ℝ σ → ℝ}
    (hF : Integrable (fun z => F z * (1 + ‖z‖) ^ (j + k)) (stdGaussian (EuclideanSpace ℝ σ))) :
    ∫ w : EuclideanSpace ℝ σ × EuclideanSpace ℝ σ,
        F ((√2)⁻¹ • (w.1 - w.2)) * eval w.1.ofLp (hermiteMap p) * eval w.2.ofLp (hermiteMap q)
        ∂(stdGaussian (EuclideanSpace ℝ σ)).prod (stdGaussian (EuclideanSpace ℝ σ)) =
      (-1) ^ k * (√2)⁻¹ ^ (j + k) *
        ∫ z, F z * eval z.ofLp (hermiteMap (p * q)) ∂stdGaussian (EuclideanSpace ℝ σ) := by
  sorry

variable [DecidableEq σ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U V : Ω → EuclideanSpace ℝ σ}

/-- §4.3. The barycentre of two independent Gaussian vectors is independent of their difference. -/
theorem indepFun_barycentre_sub {m₁ m₂ : EuclideanSpace ℝ σ} {S₁ S₂ : Matrix σ σ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (hS : (S₁ + S₂).PosDef)
    (hU : HasLaw U (multivariateGaussian m₁ S₁) P) (hV : HasLaw V (multivariateGaussian m₂ S₂) P)
    (hUV : IndepFun U V P) :
    IndepFun (fun ω => U ω - Matrix.toEuclideanLin (S₁ * (S₁ + S₂)⁻¹) (U ω - V ω))
        (fun ω => U ω - V ω) P ∧
      HasLaw (fun ω => U ω - Matrix.toEuclideanLin (S₁ * (S₁ + S₂)⁻¹) (U ω - V ω))
        (multivariateGaussian (m₁ - Matrix.toEuclideanLin (S₁ * (S₁ + S₂)⁻¹) (m₁ - m₂))
          (S₁ - S₁ * (S₁ + S₂)⁻¹ * S₁)) P := by
  sorry

/-- §4.3. Only the weights inverse to the variances give independence. -/
theorem indepFun_smul_add_smul_sub_iff [Nonempty σ] {m₁ m₂ : EuclideanSpace ℝ σ} {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hU : HasLaw U (multivariateGaussian m₁ (v₁ • (1 : Matrix σ σ ℝ))) P)
    (hV : HasLaw V (multivariateGaussian m₂ (v₂ • (1 : Matrix σ σ ℝ))) P)
    (hUV : IndepFun U V P) (a b : ℝ) :
    IndepFun (fun ω => a • U ω + b • V ω) (fun ω => U ω - V ω) P ↔ a * v₁ = b * v₂ := by
  sorry

end Two

/-! ## Layer 5: Cartesian tensors -/

section Tensors

variable {σ : Type*} [Fintype σ]

/-- §5.1. Derivatives of the Gaussian are Hermite polynomials times the Gaussian. -/
theorem iteratedFDeriv_exp_neg_norm_sq (k : ℕ) (x : EuclideanSpace ℝ σ)
    (w : Fin k → EuclideanSpace ℝ σ) :
    iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ σ => Real.exp (-‖y‖ ^ 2 / 2)) x w =
      (-1) ^ k * Real.exp (-‖x‖ ^ 2 / 2) *
        eval x.ofLp (hermiteMap (∏ j, ∑ i, C (w j i) * X i)) := by
  sorry

/-- The explicit harmonic projection of a homogeneous polynomial of degree `k`. -/
def harmonicProjection {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (p : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    ((-1) ^ j / (2 ^ j * j.factorial *
        ∏ i ∈ Finset.range j, (2 * k + Fintype.card σ - 4 - 2 * i : ℚ)) : ℚ) •
      (normSq σ R ^ j * (laplacian ^ j) p)

/-- §5.2. The projection is harmonic and differs from the polynomial by a multiple of `r²`. -/
theorem harmonicProjection_spec {R : Type*} [CommRing R] [Algebra ℚ R] [Nonempty σ] {k : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous k) :
    harmonicProjection k p ∈ harmonicSubmodule σ R k ∧
      normSq σ R ∣ p - harmonicProjection k p := by
  sorry

end Tensors

/-! ## Names used from Mathlib -/

#check @ProbabilityTheory.stdGaussian
#check @ProbabilityTheory.multivariateGaussian
#check @ProbabilityTheory.multivariateGaussian_of_not_posSemidef
#check @ProbabilityTheory.stdGaussian_map
#check @ProbabilityTheory.HasGaussianLaw.iIndepFun_of_covariance_inner
#check @ProbabilityTheory.HasLaw
#check @MeasureTheory.Measure.toSphere
#check @MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd
#check @MvPolynomial.IsHomogeneous
#check @MvPolynomial.pderiv
#check @Polynomial.hermite
#check @HilbertBasis
#check @iteratedFDeriv
#check @fourierIntegral_gaussian
#check @Real.Gamma
#check @Complex.besselJ

end TauCetiRoadmap.HermiteExpansionsInPolarCoordinates
