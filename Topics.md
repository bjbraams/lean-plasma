# High-temperature plasma theory for Lean 4

This document surveys results in high-temperature plasma theory that are worth
formalizing in Lean 4, with magnetic confinement fusion as the central application.
How does a distribution of particles produce a pressure and a current? Which magnetic
fields can support that pressure? Which orbits stay confined, what transports energy
across magnetic surfaces, and under what conditions can fusion heating balance the
losses? These questions connect the sections below. Tokamaks and stellarators share
much of the theory and differ in instructive ways where symmetry enters.

The scope is fully ionized, predominantly nonrelativistic plasma, with selected edge
models, energetic particles, runaway electrons and a short comparison with inertial
confinement. Nuclear cross sections, atomic rates, empirical confinement laws and
operational limits enter as supplied data with stated domains. Engineering design and
prediction of the performance of a particular device lie outside the scope.

The physics is intended for PhyslibAlpha and eventually Physlib. General mathematics
needed for it is intended for Mathlib or TauCeti.

## How to read the survey

Each section states a model and lists numbered targets. A target such as **GYRO.2** is
meant to be one theorem or a small group of closely related lemmas. Its tag gives the
kind of result and an estimate of difficulty.

- **D**, a definition with its basic interface.
- **I**, an exact result within the stated model.
- **C**, a conditional derivation, where one model is obtained from another under an
  explicit ordering, closure or approximation.
- **A**, an analytic theorem about limits, regularity, existence or error bounds.
- **X**, a worked example, limiting case or counterexample.
- **P**, a pointer to a separate long-term project. It is recorded for orientation and
  needs its own plan before work starts.

The digit is 1 for a direct calculation on existing library material, 2 for work that
needs several new lemmas or a new interface, and 3 for a substantial development.
The digit does not say whether a target is formalized.

*Needs* lists the targets that should come first, and entries B1 to B12 refer to the
mathematical developments in [Appendix A](#appendix-a-libraries-and-mathematical-developments).
Prerequisites within a family that are evident from the numbering are omitted. The
conventions of §1 are assumed everywhere. *Library* notes say what the
libraries on which this project builds provide. The physics is formalized in `Alpha/`, for
later transfer to PhyslibAlpha. [Development.md](Development.md) gives the state of each group
of targets, the organization of the code and an order for further work.

- [I. Foundations](#part-i-foundations)
- [II. Electrostatic equilibria and elementary modes](#part-ii-electrostatic-equilibria-and-elementary-modes)
- [III. Waves and collisionless stability](#part-iii-waves-and-collisionless-stability)
- [IV. Collisions and transport](#part-iv-collisions-and-transport)
- [V. Magnetized particle motion](#part-v-magnetized-particle-motion)
- [VI. Magnetohydrodynamics](#part-vi-magnetohydrodynamics)
- [VII. Magnetic confinement](#part-vii-magnetic-confinement)
- [VIII. Drift waves and turbulence](#part-viii-drift-waves-and-turbulence)
- [IX. Fusion energy and exhaust](#part-ix-fusion-energy-and-exhaust)
- [Appendix A. Libraries and mathematical developments](#appendix-a-libraries-and-mathematical-developments)
- [References](#references)

## Part I. Foundations

### 1. Conventions, notation and scales

Work in SI units with $\mu_0\epsilon_0c^2=1$. Species $s$ form a finite type, with
$m_s>0$, $e>0$, $q_e=-e$ and $q_i=Z_ie$ for positive ions. Write $B=|\mathbf B|$ and
$\mathbf b=\mathbf B/B$ where $B>0$. Fix
$$
\Omega_s=q_sB/m_s,\quad \omega_{ps}^2=n_sq_s^2/(\epsilon_0m_s),\quad
v_{ts}=\sqrt{2T_s/m_s},\quad \rho_s^{\rm th}=v_{ts}/|\Omega_s| .
$$
The gyrofrequency $\Omega_s$ carries the sign of the charge. Waves vary as
$e^{i(\mathbf k\cdot\mathbf x-\omega t)}$, so growth means
$\mathop{\mathrm{Im}}\omega>0$. Take $\beta_s=2\mu_0p_s/B^2$.

**Temperature.** Lean definitions and public statements use Physlib's absolute
`Temperature`, written $\Theta_s$ here, with the Boltzmann constant $k_B$ displayed, in
keeping with SI units. For example $v_{ts}=\sqrt{2k_B\Theta_s/m_s}$ and
$p_s=n_sk_B\Theta_s$. In the formulas of this survey $T_s$ is only an abbreviation for the
energy $k_B\Theta_s$, as is usual in plasma physics. Energy forms of a result are derived
as lemmas. Data quoted in electron volts are converted by $\Theta=\mathcal E/k_B$.
Physlib's `Temperature` includes absolute zero, so state $\Theta_s>0$ wherever a thermal
distribution or a division by temperature needs it. Other thermal-speed conventions, such
as $\sqrt{k_B\Theta/m}$, are related by lemmas.

Follow Physlib in passing the constant as an argument `kB : BoltzmannConstant`, which is
positive by definition. Its SI value is `boltzmannConstant SI`. Since `Temperature.β`
already denotes inverse temperature, give the ratio of plasma to magnetic pressure a
descriptive name such as `plasmaBeta`.

**Notation.** Plasma physics reuses letters heavily. The following choices hold in
all sections, and letters described as local are used only where indicated.

- $f_s$ is a number distribution in velocity, $n_s$ density, $\mathbf u_s$ mean
  velocity, $\mathsf P_s$ the pressure tensor, $p_s$ the scalar pressure and
  $\mathbf h_s$ the conductive heat flux.
- $\rho$ is mass density and $\rho_c$ charge density. A superscript or subscript marks
  any gyroradius, as in $\rho^{\rm th}$ and $\rho_{\rm snd}$.
- $u_\parallel$ is the parallel velocity coordinate of a guiding center and $\mu$ its
  magnetic moment. $\mathcal E$ is the energy of a particle.
- $\eta$ is electrical resistivity. Magnetic diffusivity is $\eta/\mu_0$.
- $\psi$ is signed poloidal flux divided by $2\pi$ and $\Phi$ toroidal flux divided by
  $2\pi$. $\iota$ is the rotational transform, $q_{\rm saf}$ the safety factor and
  $\epsilon_a=r/R_0$ the inverse aspect ratio. $\phi$ is the electrostatic potential
  and $\varphi$ the toroidal angle.
- $\mathsf K$ is the relative permittivity tensor, and its entries $S,D,P,R,L$ are
  local to §10. $k_D=1/\lambda_D$ is the inverse Debye length.
- $H_m$ is magnetic helicity, $\mathbf B_1$ a perturbed magnetic field and
  $\boldsymbol\xi$ a displacement.
- $Q$ denotes fusion gain only. $\Gamma_s$ is a particle flux.
- $\langle\cdot\rangle$ is a flux-surface average in Parts VII and IX. The reactivity
  $\langle\sigma v\rangle$ is the one exception.

**Standing hypotheses.** First prove local identities for classical solutions with the
derivatives displayed. For integration use a torus, a specified bounded domain with
boundary traces, or all space with integrable derivatives and vanishing boundary
fluxes. Start velocity integrations with Schwartz decay uniform on compact time
intervals, and strengthen hypotheses for logarithms and singular weights. State
domination, integrability and nonzero denominators explicitly. In Lean a division by
zero and a nonintegrable integral have default values that cannot justify a physical
conclusion.

*Library.* Physlib has `Space`, `Time`, `ElectricField`, `MagneticField`, `EMSystem`
with its speed of light, gradient, divergence and curl on `Space`, and dimensional
quantities with conversion between unit systems. `Physlib.Units.WithDim.Energy` defines
the electron volt.

- **CONV.1** [D1] Define a plasma species by mass, charge and, separately, its density
  and its `Temperature`.
- **CONV.2** [I1] Prove positivity and scaling laws for $\omega_{ps}$, $v_{ts}$,
  $\Omega_s$ and $\rho_s^{\rm th}$, and the change of sign of $\Omega_s$ with charge and
  with field reversal. *Needs* CONV.1.
- **CONV.3** [I1] Define the thermal energy $k_B\Theta_s$, relate it to kelvin and electron
  volts through Physlib's units, and supply the lemmas that pass between the two forms. *Needs* CONV.1.
- **SCALE.1** [I1] Derive the identities between Debye length, skin depth
  $c/\omega_{ps}$, thermal gyroradius and beta. For example
  $(\rho_s^{\rm th}\omega_{ps}/c)^2=\beta_s$ for $p_s=n_sT_s$. *Needs* CONV.2.
- **SCALE.2** [D2] Fix a form for asymptotic statements. A claim consists of a
  parameterized family, a limit, the variables held fixed and a remainder in a stated
  norm. Nondimensionalize before dropping terms. An exact identity of a reduced model
  needs no convergence theorem for its parent.
- **CALC.1** [I1] Prove the vector identities used below that Physlib lacks, such as
  $\nabla\cdot(\mathbf E\times\mathbf B)$ and $\nabla\times(\mathbf u\times\mathbf B)$,
  for fields on `Space`.
- **CALC.2** [I2] Give gradient, divergence and curl in cylindrical coordinates for
  $R>0$, with the orthonormal frame $(\mathbf e_R,\mathbf e_\varphi,\mathbf e_Z)$ right
  handed. Treat regularity on the axis separately. *Needs* CALC.1.

**Syntheses and textbooks.** [Beresnyak (2023)](#ref-nrl), fundamental plasma parameters;
[Gurnett and Bhattacharjee (2017)](#ref-gurnett), plasma
scales and dimensionless parameters.

**Original and research works.** [Debye and Hückel (1923)](#ref-debyehueckel1923),
screening as a characteristic scale.

### 2. Charged particles

The equation of motion is $\dot{\mathbf x}=\mathbf v$,
$m\dot{\mathbf v}=q(\mathbf E+\mathbf v\times\mathbf B)$.

*Library.* PhyslibAlpha has charged particles in `ClassicalMechanics/ChargedParticle/`,
with the Lorentz force, the equation of motion and the energy laws, contributed from this
project. Physlib has Lagrangian and Hamiltonian mechanics, equivalence of Lagrangians that
differ by a total time derivative, and time derivatives of cross products. A keyword search
found no cyclotron motion in either.

- **ORBIT.1** [D1] Define a solution of the Lorentz force equation in prescribed fields
  and derive the work identity $\frac{d}{dt}\frac{m|\mathbf v|^2}2=q\mathbf E\cdot\mathbf v$.
- **ORBIT.2** [I1] Deduce conservation of speed in a purely magnetic field and of
  $m|\mathbf v|^2/2+q\phi$ in static fields. *Needs* ORBIT.1.
- **ORBIT.3** [I2] Obtain the equation of motion from the Lagrangian
  $m|\mathbf v|^2/2+q\mathbf A\cdot\mathbf v-q\phi$. Show that a gauge transformation
  changes it by a total time derivative.
- **ORBIT.4** [I2] Prove conservation of the canonical momentum conjugate to a cyclic
  coordinate, with the gauge specified. *Needs* ORBIT.3.
- **GYRO.1** [I1] For uniform $\mathbf B\ne0$ and $\mathbf E=0$ give the explicit
  solution. The perpendicular velocity rotates about $\mathbf b$ through the angle
  $-\Omega t$, so positive charges rotate clockwise when seen with $\mathbf b$ pointing
  towards the observer.
- **GYRO.2** [I1] Prove period $2\pi/|\Omega|$ and gyroradius $v_\perp/|\Omega|$, and show
  that the gyrocenter $\mathbf x+\mathbf v\times\mathbf b/\Omega$ moves uniformly along
  $\mathbf b$. *Needs* GYRO.1.
- **GYRO.3** [I1] Prove uniqueness from the energy of the difference of two solutions.
- **GYRO.4** [I2] Add uniform static $\mathbf E$ and a constant force $\mathbf F$. Derive
  the drift $(q\mathbf E+\mathbf F)\times\mathbf B/(qB^2)$ and the parallel acceleration.
  Recover the charge-independent electric drift. *Needs* GYRO.1.
- **GYRO.5** [X1] Check the field-free case from the original equation, since the formulas
  above divide by $B$.

**Relativistic motion.** Newton's law keeps the form
$\dot{\mathbf p}=q(\mathbf E+\mathbf v\times\mathbf B)$ with another relation between momentum
and velocity. Take the momentum as the variable and set
$$
\gamma=\sqrt{1+|\mathbf p|^2/(m^2c^2)},\qquad \mathbf v=\mathbf p/(\gamma m),\qquad
\mathcal E_{\rm kin}=(\gamma-1)mc^2 ,
$$
where $m$ is the rest mass and $\Omega=qB/m$ keeps its meaning from §1.

- **RELKIN.1** [D1] Define $\gamma$, velocity and kinetic energy as functions of momentum.
  Prove $|\mathbf v|<c$, the inverse relation $\mathbf p=\gamma m\mathbf v$ for
  $|\mathbf v|<c$, and agreement of $\gamma$ with Physlib's `LorentzGroup.γ`.
- **RELKIN.2** [I1] Prove $\dot{\mathcal E}_{\rm kin}=\dot{\mathbf p}\cdot\mathbf v$ for every
  differentiable $\mathbf p(t)$. Deduce the work identity and the conservation laws of ORBIT.1
  and ORBIT.2 for relativistic motion. *Needs* RELKIN.1.
- **RELKIN.3** [I1] For uniform $\mathbf B\ne0$ and $\mathbf E=0$ show that $\gamma$ is constant
  and that the momentum rotates about $\mathbf b$ with angular frequency $-\Omega/\gamma$. Give
  the orbit, its period and its gyroradius. *Needs* RELKIN.2, GYRO.1.
- **RELKIN.4** [I2] State the covariant equation
  $m\,du^\mu/d\tau=qF^{\mu\nu}u_\nu$ for a worldline in `SpaceTime` with proper time $\tau$, in
  Physlib's sign and unit conventions. Prove its equivalence with the equation in a fixed
  frame. *Needs* RELKIN.1.

**Radiation in a magnetic field.** The model is one classical particle in vacuum. The
Liénard formula for the radiated power and the Landau–Lifshitz force are taken as
definitions, with sources, and are not derived. In a uniform field the force below follows from the
general form of that force. Reabsorption and the curvature of the
field lines are left out, although both can matter in a plasma. Put
$K=q^4/(6\pi\epsilon_0m^2c^3)$.

- **RADN.1** [D1] Define the radiated power
  $P=\frac{q^2\gamma^6}{6\pi\epsilon_0c^3}
  \bigl(|\mathbf a|^2-|\mathbf v\times\mathbf a|^2/c^2\bigr)$ for velocity $\mathbf v$ and
  acceleration $\mathbf a$. For motion under the magnetic force alone prove
  $P=KB^2\gamma^2v_\perp^2$. *Needs* RELKIN.1.
- **RADN.2** [D1] Define the Landau–Lifshitz force in a uniform static magnetic field,
  $\mathbf f=K\bigl[(\mathbf v\times\mathbf B)\times\mathbf B
  -\gamma^2|\mathbf v\times\mathbf B|^2\mathbf v/c^2\bigr]$, and prove the exact balance
  $\mathbf f\cdot\mathbf v=-P$. *Needs* RADN.1.
- **RADN.3** [I2] For motion under the magnetic force and $\mathbf f$ prove that $v_\parallel$ is
  constant. Put $\Gamma=(1-v_\parallel^2/c^2)^{-1/2}$ and $\tau_{\rm r}=m/(KB^2)$ with $B>0$. Prove
  $\dot\gamma=-(\gamma^2/\Gamma^2-1)/\tau_{\rm r}$ and, for $v_\perp\ne0$,
  $\gamma=\Gamma\coth(t/(\Gamma\tau_{\rm r})+C)$ with $C>0$. This solution is infinite at
  $t=-C\Gamma\tau_{\rm r}$, so state the results for $t\ge0$ and prove that the motion exists for
  every initial momentum. Deduce that $(\gamma-\Gamma)e^{2t/(\Gamma\tau_{\rm r})}$ tends to
  $2\Gamma e^{-2C}$. For $v_\parallel=0$ the energy finally decays at the nonrelativistic rate
  $2/\tau_{\rm r}$. *Needs* RADN.2, RELKIN.2.
- **RADN.4** [P] Derive the Liénard formula from the retarded fields of a moving point charge
  and the energy flux at large distance.

**Syntheses and textbooks.** [Beresnyak (2023)](#ref-nrl), Lorentz force and gyration;
[Gurnett and Bhattacharjee (2017)](#ref-gurnett), uniform
fields and particle orbits; [Cary and Brizard (2009)](#ref-carybrizard2009), from exact
motion to guiding centers; [Fitzpatrick (2022)](#ref-fitzpatrick2022), uniform fields,
magnetic drifts and adiabatic invariants; [Jackson (1999)](#ref-jackson1999), relativistic motion
and radiation by moving charges; [Landau and Lifshitz (1975)](#ref-landaulifshitz1975), radiation
damping in the relativistic case.

**Original and research works.** [Lorentz (1909)](#ref-lorentz), electromagnetic force
on a charge; [Liénard (1898)](#ref-lienard1898), field and radiated power of a moving charge.

### 3. Distributions and the Maxwellian

For a nonnegative $f$ with finite third absolute moment and $n>0$ define, with
$\mathbf w=\mathbf v-\mathbf u$,
$$
n=\int f\,d\mathbf v,\quad n\mathbf u=\int\mathbf vf\,d\mathbf v,\quad
\mathsf P=m\int\mathbf w\otimes\mathbf w\,f\,d\mathbf v,\quad
\mathbf h=\tfrac m2\int|\mathbf w|^2\mathbf w\,f\,d\mathbf v ,
$$
and $p=\frac13\mathop{\mathrm{tr}}\mathsf P$. The Maxwellian is
$$
M(\mathbf v)=n(\pi v_t^2)^{-3/2}\exp(-|\mathbf v-\mathbf u|^2/v_t^2).
$$

*Library.* Mathlib has multivariate Gaussian measures and Kullback–Leibler divergence.
PhyslibAlpha has velocity distributions, their moments and Gaussian distributions in
`KineticTheory/VelocityDistribution/`, contributed from this project. It has no Maxwellian
with a temperature. Physlib has the canonical ensemble.

- **MOM.1** [D1] Define the moments above and prove symmetry and positivity of
  $\mathsf P$. Where $n=0$, show that $f$ vanishes almost everywhere.
- **MOM.2** [I1] Decompose the second raw moment and split the kinetic energy into
  $mn|\mathbf u|^2/2+3p/2$. *Needs* MOM.1.
- **MOM.3** [I1] Decompose the energy flux into
  $(mn|\mathbf u|^2/2+3p/2)\mathbf u+\mathsf P\mathbf u+\mathbf h$. *Needs* MOM.1.
- **MAXW.1** [I1] Prove normalization of $M$, its mean velocity, and the relation with a
  Gaussian probability measure of variance $T/m$ in each direction.
- **MAXW.2** [I1] Prove $\mathsf P=nT\,\mathsf I$ and $\mathbf h=0$. *Needs* MOM.1, MAXW.1.
- **MAXW.3** [I2] Give a recurrence for polynomial moments and the closed form of
  $\int|\mathbf w|^{2k}M$. *Needs* MAXW.1.
- **MAXW.4** [I1] Treat the bi-Maxwellian with parallel and perpendicular temperatures.
  *Needs* MAXW.2.
- **MAXW.5** [I2] For equal masses of $f$ and $M$ prove $\int f\log(f/M)\ge0$ with
  equality precisely when $f=M$ almost everywhere. Use $0\log0=0$ and a fixed reference
  density inside dimensional logarithms.
- **MAXW.6** [I2] Deduce that the Maxwellian is the unique maximizer of entropy at fixed
  number, momentum and energy. *Needs* MAXW.5.

**Syntheses and textbooks.** [Chapman and Cowling (1970)](#ref-chapmancowling1970),
Gaussian moments and local equilibrium;
[Gurnett and Bhattacharjee (2017)](#ref-gurnett), velocity distributions.

**Original and research works.** [Maxwell (1860)](#ref-maxwell), equilibrium velocity
statistics.

### 4. Kinetic equations and exact fluid moments

The kinetic equation for each species is
$$
\partial_tf_s+\mathbf v\cdot\nabla_xf_s+
(q_s/m_s)(\mathbf E+\mathbf v\times\mathbf B)\cdot\nabla_vf_s=C_s ,
$$
coupled to Maxwell's equations through $\rho_c=\sum_sq_sn_s$ and
$\mathbf J=\sum_sq_sn_s\mathbf u_s$. Immobile backgrounds enter the sources explicitly.

*Library.* Physlib's `ThreeDimension.MaxwellEquations` derives the four equations for an
electromagnetic potential and current density. A keyword search found no Vlasov
equation in Physlib or PhyslibAlpha. [Miller](#ref-miller) reports a Lean formalization of
the Vlasov equation with a Lipschitz gradient force: well-posedness forward in time,
Dobrushin's stability estimate and the mean-field limit. It has no Coulomb force and no
electromagnetic field. The targets below take solutions as given and are complementary.

- **VM.1** [D2] Define the collisionless Vlasov–Maxwell system, electrostatic
  Vlasov–Poisson and models with collisions as separate structures. On a periodic Poisson
  domain require zero mean charge and fix the mean of $\phi$.
- **CHAR.1** [I1] Prove that the phase-space force field has zero divergence.
- **CHAR.2** [I2] Prove that a differentiable characteristic flow preserves volume and
  that solutions are transported along it. *Needs* CHAR.1.
- **CHAR.3** [I1] Prove that a function of first integrals is a stationary solution in
  static fields, and that a stationary solution is constant on trajectories (Jeans).
- **CHAR.4** [X1] Show by free streaming at fixed speed that stationarity alone does not
  give a function of energy. Factorization through invariants needs further hypotheses,
  such as continuity and a dense orbit in each joint level set. *Needs* CHAR.3.
- **HIER.1** [I2] Test the kinetic equation against a velocity polynomial and move the
  force derivative onto it by parts. This is the single identity from which HIER.2 to
  HIER.4 follow. *Needs* VM.1.
- **HIER.2** [I2] Derive continuity and momentum balance
  $$
  m_sn_s(\partial_t+\mathbf u_s\cdot\nabla)\mathbf u_s=
  q_sn_s(\mathbf E+\mathbf u_s\times\mathbf B)-\nabla\cdot\mathsf P_s+\mathbf R_s
  $$
  without particle sources, where $\mathbf R_s=m_s\int\mathbf vC_s\,d\mathbf v$.
  *Needs* MOM.1.
- **HIER.3** [I2] Derive the internal-energy equation, retaining heat flux, pressure work
  and collisional exchange. *Needs* HIER.2, MOM.3.
- **HIER.4** [I2] Derive the evolution of $\mathsf P_s$ and display the third moment in
  it. *Needs* HIER.2.
- **HIER.5** [D1] Define cold, barotropic, adiabatic, gyrotropic and heat-conducting
  closures as distinct hypotheses. A scalar pressure alone supplies no energy equation.

**Syntheses and textbooks.** [Gurnett and Bhattacharjee (2017)](#ref-gurnett), kinetic
and moment equations; [Krall and Trivelpiece (1973)](#ref-kralltrivelpiece1973), plasma
models and closures; [Hazeltine and Waelbroeck (2004)](#ref-hazeltinewaelbroeck),
hierarchy of kinetic and fluid models.

**Original and research works.** [Vlasov (1938)](#ref-vlasov), self-consistent
collisionless transport; [Grad (1949)](#ref-grad1949), moment hierarchy;
[Jeans (1915)](#ref-jeans1915), stationary distributions and first integrals;
[Miller (2026)](#ref-miller), formalized mean-field limit.

### 5. Conservation laws

*Library.* Physlib has Maxwell's equations, and PhyslibAlpha derives charge conservation
on a box from them. A keyword search found no Poynting theorem in either.

- **BAL.1** [I1] Derive $\partial_t\rho_c+\nabla\cdot\mathbf J=0$ from Maxwell's equations
  and, independently, from the species continuity equations.
- **BAL.2** [I1] Derive Poynting's identity
  $$
  \partial_t\Big(\frac{\epsilon_0E^2}2+\frac{B^2}{2\mu_0}\Big)
  +\nabla\cdot\frac{\mathbf E\times\mathbf B}{\mu_0}=-\mathbf J\cdot\mathbf E .
  $$
  *Needs* CALC.1.
- **BAL.3** [I1] Prove that both divergence constraints persist in time once they hold
  initially and charge is conserved. *Needs* BAL.1.
- **BAL.4** [I2] Combine BAL.2 with the species energy equations into total energy
  conservation. *Needs* BAL.2, HIER.3.
- **BAL.5** [I2] Prove total momentum balance with field momentum
  $\epsilon_0\mathbf E\times\mathbf B$ and Maxwell stress
  $\epsilon_0(\mathbf E\otimes\mathbf E-\frac12E^2\mathsf I)+\mu_0^{-1}(\mathbf B\otimes\mathbf B-\frac12B^2\mathsf I)$.
  Keep forces on fixed backgrounds and fluxes through walls. *Needs* HIER.2.
- **BAL.6** [I2] Deduce angular momentum balance from symmetry of the total stress.
  *Needs* BAL.5.
- **CAS.1** [I2] For collisionless transport prove conservation of $\int G(f)$ in three
  separate theorems, for periodic, decaying and specularly reflecting solutions.
  *Needs* CHAR.1.
- **CAS.2** [X1] Contrast conserved fine-grained entropy with the growing entropy of a
  velocity diffusion model. *Needs* CAS.1, QL.1.

**Syntheses and textbooks.** [Goedbloed et al. (2019)](#ref-goedbloedkeppenspoedts2019),
energy and momentum balances; [Nicholson (1983)](#ref-nicholson1983), collisionless
invariants.

**Original and research works.** [Poynting (1884)](#ref-poynting), electromagnetic
energy flux.

### 6. From two fluids to one

For a singly charged quasineutral pair with $n_e=n_i=n$, write $\mathbf u$ for the mass
velocity. For ions of charge $Z_ie$ replace $n_i$ by $n_e/Z_i$ and repeat the algebra.

*Library.* [Bekheet's library](#ref-bekheet) defines two-fluid, ideal and resistive MHD
systems as structures and derives the induction equation for a given Ohm's law.

- **OHM.1** [I1] Invert the definitions of $\mathbf u$ and $\mathbf J$,
  $$
  \mathbf u_i=\mathbf u+\frac{m_e}{m_i+m_e}\frac{\mathbf J}{en},\qquad
  \mathbf u_e=\mathbf u-\frac{m_i}{m_i+m_e}\frac{\mathbf J}{en},
  $$
  and note that setting the two velocities equal would remove the current.
- **OHM.2** [I2] Sum the momentum equations, retaining the relative-flow stress.
  *Needs* OHM.1, HIER.2.
- **OHM.3** [I1] Rearrange electron momentum into the generalized Ohm's law
  $$
  \mathbf E+\mathbf u_i\times\mathbf B=
  \frac{\mathbf J\times\mathbf B-\nabla\cdot\mathsf P_e+\mathbf R_e}{en}
  -\frac{m_e}e(\partial_t+\mathbf u_e\cdot\nabla)\mathbf u_e ,
  $$
  identify the Hall, pressure, friction and inertia terms, and convert exactly to
  $\mathbf u$. *Needs* OHM.1, HIER.2.
- **RED.1** [D1] Define the low-frequency field equations with
  $\nabla\times\mathbf B=\mu_0\mathbf J$ and derive $\nabla\cdot\mathbf J=0$. State which
  Maxwell equations survive. Quasineutrality replaces Gauss's law in the reduced model
  and does not force $\nabla\cdot\mathbf E=0$.
- **RED.2** [I1] Derive the ideal, Hall and resistive induction equations. For constant
  $\eta$ the diffusion term is $(\eta/\mu_0)\Delta\mathbf B$. *Needs* RED.1, OHM.3.
- **RED.3** [I1] Derive the pressure-gradient battery term and show that the Hall term
  does no work in $\mathbf J\cdot\mathbf E$. *Needs* RED.2.

**Syntheses and textbooks.** [Goedbloed et al. (2019)](#ref-goedbloedkeppenspoedts2019),
single-fluid reductions; [Braginskii (1965)](#ref-braginskii1965), electron momentum and
friction; [Bellan (2006)](#ref-bellan), two-fluid and one-fluid models.

**Original and research works.** [Hall (1879)](#ref-hall), origin of the transverse
response; [Alfvén (1942)](#ref-alfven1942), magnetofluid dynamics.

## Part II. Electrostatic equilibria and elementary modes

### 7. Shielding and coupling

Linearize $n_s(\phi)=n_{s0}\exp(-q_s\phi/T_s)$ about a neutral background, summing over
the species that respond. Put
$k_D^2=\lambda_D^{-2}=\sum_sn_{s0}q_s^2/(\epsilon_0T_s)$.

*Library.* TauCeti treats the Newtonian kernel as a distribution, and has the outgoing kernel
$e^{ik|x|}/(4\pi|x|)$ of the Helmholtz equation away from the origin. A keyword search found no
screened kernel.

- **DEBYE.1** [I1] Solve the radial equation for $r>0$ by
  $\phi=qe^{-k_Dr}/(4\pi\epsilon_0r)$.
- **DEBYE.2** [A2] Prove $(-\Delta+k_D^2)\phi=(q/\epsilon_0)\delta_0$ as distributions on
  three-space. *Needs* DEBYE.1, B4.
- **DEBYE.3** [I1] Integrate the induced charge to obtain $-q$ when $k_D>0$.
  *Needs* DEBYE.1.
- **DEBYE.4** [A1] Bound the Taylor remainder of the linearization where $|q_s\phi|/T_s$
  is small, and show that the bound fails near a point charge.
- **COUP.1** [D1] Define $N_D=n\lambda_D^3$ for a stated reference density and relate it
  to the ratio of Coulomb to thermal energy in a one-component model.
- **COUP.2** [D1] Define the cutoff ratio $\Lambda_c=b_{\max}/b_{\min}>1$ separately from
  $N_D$. Keep $\log\Lambda_c$ as a positive input when no cutoff model is given.

**Syntheses and textbooks.** [Gurnett and Bhattacharjee (2017)](#ref-gurnett), linear
screening and the plasma parameter.

**Original and research works.** [Debye and Hückel (1923)](#ref-debyehueckel1923),
electrolyte origin of the screening model.

### 8. Oscillations, sound and beams

- **LANG.1** [I1] Derive cold electron oscillations at $\omega_{pe}$ with fixed
  neutralizing ions.
- **LANG.2** [I1] For the longitudinal adiabatic electron fluid with $\gamma_e=3$ derive
  $\omega^2=\omega_{pe}^2+3k^2T_e/m_e$ exactly. The kinetic counterpart is LANDAU.3.
- **SOUND.1** [I1] For singly charged adiabatic ions and Boltzmann electrons derive
  $\omega^2/k^2=[\gamma_iT_i+T_e/(1+k^2\lambda_{De}^2)]/m_i$ for $k\ne0$.
- **SOUND.2** [C1] Derive the quasineutral sound speed with electron pressure derivative
  $\gamma_eT_e$. State the mass and temperature orderings under which damping is small
  before calling it a kinetic mode.
- **BEAM.1** [I1] For longitudinal perturbations of cold streams derive
  $1=\sum_s\omega_{ps}^2/(\omega-ku_s)^2$ away from poles.
- **BEAM.2** [I1] For two equal electron beams at $\pm U$ over fixed ions put $a=k^2U^2$
  and let $\omega_p^2$ be the sum of the two squared plasma frequencies. Show
  $(\omega^2-a)^2=\omega_p^2(\omega^2+a)$ and prove temporal instability exactly for
  $0<a<\omega_p^2$. Check coincident streams in the original equation. *Needs* BEAM.1.

**Syntheses and textbooks.** [Nicholson (1983)](#ref-nicholson1983), electrostatic
dispersion; [Stix (1992)](#ref-stix1992), fluid limits; [Bellan (2006)](#ref-bellan),
streaming instabilities.

**Original and research works.** [Bohm and Gross (1949a)](#ref-bohmgross1949a), thermal
correction; [Bohm and Gross (1949b)](#ref-bohmgross1949b), excitation and damping.

### 9. Stationary kinetic structures

In a periodic one-dimensional potential well a stationary distribution may depend on the
energy $mv^2/2+q\phi$, with distinct passing populations in the two directions. After
subtracting the passing density from the density that Poisson's equation requires, the
trapped density is an Abel integral
$\mathcal Ag(x)=\int_0^xg(t)(x-t)^{-1/2}\,dt$ in shifted and scaled energy.

- **BGK.1** [A2] Prove $\mathcal A(\mathcal Ag)(x)=\pi\int_0^xg(t)\,dt$ and the resulting
  inversion formula. *Needs* B3.
- **BGK.2** [C2] Reduce the trapped-particle problem to BGK.1, requiring the remainder to
  be a single-valued function of potential on each well. *Needs* CHAR.3.
- **BGK.3** [X2] Construct one explicit Bernstein–Greene–Kruskal equilibrium, checking
  nonnegativity, integrability and matching at the separatrix. *Needs* BGK.1, BGK.2.
- **BGK.4** [X1] Give a potential whose formal inverse is negative somewhere, so that no
  equilibrium of this kind exists. *Needs* BGK.1.

Prescribing the distributions and solving for a periodic potential is a separate
nonlinear boundary-value problem.

**Syntheses and textbooks.** [Davidson (1972)](#ref-davidson1972), nonlinear
electrostatic structures.

**Original and research works.**
[Bernstein et al. (1957)](#ref-bernsteingreenekruskal1957), trapped and passing
populations.

## Part III. Waves and collisionless stability

### 10. Cold electromagnetic waves

Linearize a homogeneous, stationary, neutral cold plasma about
$\mathbf B_0=B_0\mathbf e_z$. For nonzero frequency away from the cyclotron poles the
relative permittivity is
$$
\mathsf K=\begin{pmatrix}S&-iD&0\\ iD&S&0\\0&0&P\end{pmatrix},\qquad
R,L=1-\sum_s\frac{\omega_{ps}^2}{\omega(\omega\pm\Omega_s)},\qquad
P=1-\sum_s\frac{\omega_{ps}^2}{\omega^2},
$$
where $R=S+D$ takes the plus sign and $L=S-D$ the minus sign. The refractive index is
$\mathbf n=c\mathbf k/\omega$, at angle $\theta$ to the field.

- **STIX.1** [I2] Derive $\mathsf K$ by solving the species momentum equations in circular
  components.
- **STIX.2** [I1] Prove that $\mathsf K$ is Hermitian at real regular frequencies and
  prove the field-reversal identities. Use a bilinear dot product in the wave equation
  and the conjugate pairing for power. *Needs* STIX.1.
- **DISP.1** [I1] Show that a nonzero polarization exists exactly when
  $\det(\mathbf n\otimes\mathbf n-n^2\mathsf I+\mathsf K)=0$.
- **DISP.2** [I1] With $x=n^2$ reduce this to $A_dx^2-B_dx+C_d=0$, where
  $$
  A_d=S\sin^2\theta+P\cos^2\theta,\quad
  B_d=RL\sin^2\theta+PS(1+\cos^2\theta),\quad C_d=PRL .
  $$
  *Needs* DISP.1.
- **DISP.3** [I1] Prove
  $B_d^2-4A_dC_d=(RL-PS)^2\sin^4\theta+4P^2D^2\cos^2\theta$ and deduce real roots in the
  regular lossless quadratic case. *Needs* DISP.2.
- **DISP.4** [I1] Recover $n^2=R$, $n^2=L$ along the field and $n^2=P$, $n^2=RL/S$ across
  it, where the divisions are valid. Treat longitudinal modes separately. *Needs* DISP.2.
- **DISP.5** [A1] Characterize cutoffs by $C_d=0$. At $A_d=0$ show which branch diverges
  and find the cancellations. *Needs* DISP.3.
- **CMA.1** [I2] For electrons over fixed ions put $X=\omega_{pe}^2/\omega^2$ and
  $Y=|\Omega_e|/\omega$ with $\omega>0$. Derive the Appleton–Hartree formula on regular
  branches,
  $$
  x=1-\frac{2X(1-X)}{2(1-X)-Y^2\sin^2\theta
  \pm\sqrt{Y^4\sin^4\theta+4(1-X)^2Y^2\cos^2\theta}} .
  $$
  *Needs* DISP.3.
- **CMA.2** [I1] Recover $\omega_{\rm UH}^2=\omega_{pe}^2+\Omega_e^2$ from $S=0$ with fixed
  ions. *Needs* STIX.1.
- **CMA.3** [C2] Derive the lower-hybrid, whistler and ion-cyclotron limits with the
  mass-ratio and frequency orderings explicit. *Needs* DISP.4.
- **CMA.4** [P3] Construct the full Clemmow–Mullaly–Allis partition for a species mixture,
  using cutoffs, poles, resonance cones and root degeneracies.

**Syntheses and textbooks.** [Stix (1992)](#ref-stix1992), signed gyrofrequency and
polarization conventions; [Fitzpatrick on cold waves](#ref-cold), polynomial and
discriminant; [Allis et al. (1963)](#ref-allisbuchsbaumbers1963), propagation regions;
[Fitzpatrick (2022)](#ref-fitzpatrick2022), cutoffs, resonances and propagation;
[Hutchinson (2002)](#ref-hutchinson), refractive index as a measurement of density.

**Original and research works.** [Hartree (1931)](#ref-hartree1931), magnetoionic
propagation; [Appleton (1932)](#ref-appleton1932), ionospheric dispersion.

### 11. Magnetohydrodynamic waves

For a uniform static ideal plasma with adiabatic index $\gamma$ set
$a^2=\gamma p/\rho$ and $v_A^2=B^2/(\mu_0\rho)$. The equations are those of §23.

- **MHDW.1** [I2] Factor the constrained linear system into the entropy mode, the shear
  wave with squared phase speed $h=v_A^2\cos^2\theta$ and the compressive polynomial
  $x^2-(a^2+v_A^2)x+a^2h$. *Needs* IDEAL.1.
- **MHDW.2** [I1] Prove nonnegative roots and the ordering $x_{\rm slow}\le h\le x_{\rm fast}$
  by evaluating the polynomial at $h$. Characterize equality. *Needs* MHDW.1.
- **MHDW.3** [I1] Describe the zero-frequency subspace at perpendicular propagation
  without dividing by the frequency. *Needs* MHDW.1.
- **MHDW.4** [C3] Derive the inertial and kinetic Alfvén corrections in separately stated
  two-fluid orderings and compare their parallel electric fields.

**Syntheses and textbooks.** [Freidberg (2014)](#ref-freidberg2014), ideal wave modes;
[Goedbloed et al. (2019)](#ref-goedbloedkeppenspoedts2019), wave geometry and
degeneracies.

**Original and research works.** [Alfvén (1942)](#ref-alfven1942), shear wave;
[Friedrichs and Kranzer (1958)](#ref-friedrichskranzer1958), magnetohydrodynamic wave
families.

### 12. The plasma dispersion function

*Library.* TauCeti has the entire Dawson function $\mathcal D$ with
$\mathcal D'(z)=1-2z\mathcal D(z)$. The formula in ZFUN.1 therefore gives a definition
without further prerequisites. TauCeti also has the Faddeeva function $w$, with
$Z(z)=i\sqrt\pi w(z)$. The function $Z$ is general mathematics and is in
`Alpha/Mathematics/SpecialFunctions/`.

- **ZFUN.1** [D1] Define $Z(z)=i\sqrt\pi e^{-z^2}-2\mathcal D(z)$. Prove that it is entire,
  that $Z(0)=i\sqrt\pi$ and that $Z'(z)=-2(1+zZ(z))$. *Needs* B6.
- **ZFUN.2** [A2] For $\mathop{\mathrm{Im}}z>0$ prove
  $Z(z)=\pi^{-1/2}\int_{\mathbb R}e^{-t^2}/(t-z)\,dt$. *Needs* ZFUN.1.
- **ZFUN.3** [A2] Prove the principal-value formula on the real axis, with imaginary part
  $\sqrt\pi e^{-x^2}$, and the correction $2i\sqrt\pi e^{-z^2}$ to the straight integral in
  the lower half-plane. *Needs* ZFUN.2, B7.
- **ZFUN.4** [I1] Derive the power series at zero and the recurrence for
  Gaussian-weighted Cauchy moments. *Needs* ZFUN.2.
- **ZFUN.5** [A3] Prove sectorial asymptotic expansions with remainder bounds.
  *Needs* ZFUN.2.

**Syntheses and textbooks.** [Fried and Conte (1961)](#ref-friedconte1961),
normalization and analytic continuation; [Swanson (2003)](#ref-swanson2003),
susceptibility formulas.

**Original and research works.** [Landau (1946)](#ref-landau1946), contour prescription.

### 13. Phase mixing and Landau damping

*Library.* [Bedrossian](#ref-bedrossian) reports a Lean formalization of nonlinear Landau
damping on the torus for Gevrey index $1/3<s<1$ and small backgrounds. The targets below
concern the linear theory for a Maxwellian of any size and are complementary.

For a Maxwellian electron equilibrium with fixed ions, $k>0$,
$\lambda_{De}^2=T_e/(m_e\omega_{pe}^2)$ and $z=\omega/(kv_{te})$, put $d=k\lambda_{De}$.

- **MIX.1** [I1] Solve free streaming on a spatial torus and identify a nonzero density
  mode with the velocity Fourier transform of the data at $\mathbf kt$.
- **MIX.2** [A1] Deduce decay from the Riemann–Lebesgue lemma and rates by integration by
  parts. *Needs* MIX.1.
- **MIX.3** [X1] Show that the phase-space norm of the distribution is preserved while the
  density decays. *Needs* MIX.1.
- **LANDAU.1** [I2] Derive the dielectric function $1+(1+zZ(z))/d^2$. *Needs* ZFUN.2.
- **LANDAU.2** [A3] For $d\to0^+$ locate a simple zero of its continuation near
  $+\omega_{pe}$. *Needs* LANDAU.1, ZFUN.5.
- **LANDAU.3** [A3] Prove
  $(\mathop{\mathrm{Re}}\omega/\omega_{pe})^2=1+3d^2+O(d^4)$. *Needs* LANDAU.2.
- **LANDAU.4** [A3] Prove
  $$
  \frac{\mathop{\mathrm{Im}}\omega}{\omega_{pe}}\sim
  -\sqrt{\pi/8}\;d^{-3}\exp\Big[-\frac1{2d^2}-\frac32\Big].
  $$
  The exponentially small term must be controlled separately. A power-law error cannot
  determine its sign. *Needs* LANDAU.3, B8.
- **LANDAU.5** [A3] Solve the linear initial-value problem. State analyticity, decay,
  contour deformation and nonvanishing residues, including all equally dominant poles.
  *Needs* LANDAU.1.

**Syntheses and textbooks.** [Nicholson (1983)](#ref-nicholson1983), initial-value
formulation; [Fitzpatrick on damping](#ref-damp), weak damping calculation;
[Bellan (2006)](#ref-bellan), Landau contour.

**Original and research works.** [Landau (1946)](#ref-landau1946), linear damping;
[Bohm and Gross (1949a)](#ref-bohmgross1949a), real frequency correction;
[Mouhot and Villani (2011)](#ref-mouhotvillani2011), nonlinear damping;
[Bedrossian (2026)](#ref-bedrossian), formalized nonlinear damping.

### 14. Stability of collisionless equilibria

For one-dimensional electrostatic perturbations define
$F(v)=\sum_sq_s^2f_{s0}(v)/(\epsilon_0m_s)$. For $k>0$ the dielectric at phase velocity
$u$ in the upper half-plane is $1-k^{-2}\int F'(v)/(v-u)\,dv$.

- **PEN.1** [A3] For rapidly decaying smooth profiles with finitely many nondegenerate
  extrema, count the unstable roots by the argument principle on a contour without zeros.
  *Needs* B7.
- **PEN.2** [A3] Prove the Penrose criterion. At a minimum $u_0$ of $F$ compare $k^2$
  with $\int[F(v)-F(u_0)]/(v-u_0)^2\,dv$. Distinguish a fixed mode, the existence of some
  unstable wavenumber on the line and the discrete modes of a torus. *Needs* PEN.1.
- **PEN.3** [I2] Prove stability of single-humped profiles directly.
- **PEN.4** [X2] Work out one smooth two-stream or bump-on-tail example. *Needs* PEN.2.
- **EC.1** [I1] Consider repulsive Vlasov–Poisson on a torus with a uniform neutralizing
  background and $f_0=G(\mathcal E)$, $\mathcal E=m|\mathbf v|^2/2+q\phi$, with $G$
  decreasing. Prove that $\phi$ is constant. The charge density is a decreasing function
  of $\phi$, so multiply Poisson's equation by $\phi$ minus its neutral value and
  integrate. Energy–Casimir equilibria that vary in space therefore need an external
  potential or a nonuniform background.
- **EC.2** [I2] For $G'<0$ on its range construct a Casimir density $G_c$ with
  $G_c''(f_0)=-1/G'(\mathcal E)$. Show that $f_0$ is a critical point of energy plus
  Casimir and that the second variation, including field energy, is positive. Treat first
  the uniform case and then a prescribed external potential. *Needs* CAS.1, EC.1.
- **EC.3** [A3] Pass from formal stability to Lyapunov control of the nonlinear flow in a
  stated norm. *Needs* EC.2, B12.
- **EC.4** [A2] Prove Gardner's bound on the energy available under measure-preserving
  rearrangements.

**Syntheses and textbooks.** [Nicholson (1983)](#ref-nicholson1983), dielectric
stability tests; [Holm et al. (1985)](#ref-holmmarsdenratiuweinstein1985),
energy–Casimir method.

**Original and research works.** [Penrose (1960)](#ref-penrose1960), electrostatic
instability; [Gardner (1963)](#ref-gardner1963), energy available by rearrangement.

### 15. Hot magnetized response and wave energy

- **HOT.1** [I3] Integrate the linearized kinetic equation along unperturbed helices. For
  a Maxwellian derive the harmonic representation with weights
  $e^{-b_s}I_j(b_s)$, $b_s=k_\perp^2v_{ts}^2/(2\Omega_s^2)$. *Needs* GYRO.1, ZFUN.2.
- **HOT.2** [A2] Prove that these weights sum to one and that the interchange of sums and
  integrals is absolutely convergent. *Needs* B6.
- **HOT.3** [X2] Recover the cold limit away from resonances. *Needs* HOT.1, STIX.1.
- **HOT.4** [I2] Derive electrostatic Bernstein modes at $k_\parallel=0$ away from the
  harmonics. *Needs* HOT.1.
- **HOT.5** [I2] For an unmagnetized bi-Maxwellian derive a transverse Weibel instability
  criterion for a chosen wavevector and temperature ordering. *Needs* ZFUN.2, MAXW.4.
- **WAVE.1** [I1] For a simple lossless branch derive the group velocity by implicit
  differentiation.
- **WAVE.2** [I2] In a medium without spatial dispersion identify the electric part of the
  wave energy as
  $\frac{\epsilon_0}4\mathbf E^\dagger\partial_\omega(\omega\mathsf K_H)\mathbf E$ for peak
  phasors, and add the magnetic part.
- **WAVE.3** [I1] With $\mathsf K_A=(\mathsf K-\mathsf K^\dagger)/(2i)$ derive absorbed
  power $\frac{\omega\epsilon_0}2\mathbf E^\dagger\mathsf K_A\mathbf E$ at real frequency.
- **WAVE.4** [A2] For a weakly perturbed mode of nonzero energy $W$ prove the first-order
  relation $2\mathop{\mathrm{Im}}\omega\,W=-P_{\rm abs}$. *Needs* WAVE.2, WAVE.3.
- **WAVE.5** [P3] Derive transport of wave action and ray equations under a slow
  modulation. With spatial dispersion the energy flux has an extra term, which must be
  included before energy and group velocity are identified.

**Syntheses and textbooks.** [Stix (1992)](#ref-stix1992), wave energy and cyclotron
harmonics; [Swanson (2003)](#ref-swanson2003), hot dielectric;
[Tracy et al. (2014)](#ref-tracy), eikonal theory and mode conversion.

**Original and research works.** [Bernstein (1958)](#ref-bernstein1958), perpendicular
modes; [Weibel (1959)](#ref-weibel1959), temperature anisotropy.

## Part IV. Collisions and transport

### 16. Coulomb scattering and the Landau operator

*Library.* Physlib's `ClassicalMechanics.Scattering` contains only an open task on rigid
spheres. PhyslibAlpha has central forces and their conserved quantities, which may
support SCAT.1.

- **SCAT.1** [I2] For reduced mass $m_r$, relative speed $g>0$ and
  $b_{90}=|q_aq_b|/(4\pi\epsilon_0m_rg^2)$ derive $\tan(\chi/2)=b_{90}/b$ from the two-body
  problem.
- **SCAT.2** [I1] Integrate $2\pi b(1-\cos\chi)$ over $b_{\min}\le b\le b_{\max}$ to obtain
  $2\pi b_{90}^2\log[(b_{\max}^2+b_{90}^2)/(b_{\min}^2+b_{90}^2)]$. Prove divergence for
  large $b_{\max}$ and the leading logarithmic approximation. The physical choice of
  cutoffs is a separate input. *Needs* COUP.2.
- **LAND.1** [I1] For $\mathbf g=\mathbf v-\mathbf v'\ne0$ define
  $\mathsf U(\mathbf g)=(\mathsf I-\hat{\mathbf g}\otimes\hat{\mathbf g})/|\mathbf g|$. Prove
  that it is the Hessian of $|\mathbf g|$, even, symmetric and positive semidefinite with
  kernel $\mathbb R\mathbf g$.
- **LAND.2** [A1] Prove local integrability of $\mathsf U$ in three dimensions and
  independence of its value at zero. *Needs* LAND.1.
- **LAND.3** [I3] Put $D_{ab}h=\nabla h_a(\mathbf v)/m_a-\nabla h_b(\mathbf v')/m_b$ and take
  symmetric coefficients $\kappa_{ab}\ge0$ that include the Coulomb logarithm. From a
  consistently normalized divergence form derive, for positive data,
  $$
  \sum_a\int h_aC_a\,d\mathbf v=-\tfrac12\sum_{a,b}\kappa_{ab}\iint f_af_b'\,
  (D_{ab}h)\cdot\mathsf U(\mathbf v-\mathbf v')\,D_{ab}\log f\;d\mathbf v\,d\mathbf v' ,
  $$
  where a prime denotes evaluation at $\mathbf v'$. *Needs* LAND.2, B4.
- **LAND.4** [A2] Extend LAND.3 to densities with zeros by expanding the weighted
  logarithmic derivatives first. *Needs* LAND.3.
- **LAND.5** [P3] Derive the Balescu–Lenard operator with dynamical screening and compare
  it with the Landau operator.

**Syntheses and textbooks.** [Helander and Sigmar (2002)](#ref-helandersigmar2002),
Coulomb encounters and collision operator; [Villani (2002)](#ref-villani2002), analytic
weak formulations; [Fitzpatrick (2022)](#ref-fitzpatrick2022), Landau operator and
Rosenbluth potentials.

**Original and research works.** [Landau (1936)](#ref-landau1936), Coulomb collision
equation; [Balescu (1960)](#ref-balescu60), dynamical screening;
[Lenard (1960)](#ref-lenard), dynamical screening.

### 17. Invariants and entropy

*Library.* [Ilin](#ref-ilin) reports a complete Lean proof that a smooth positive steady
state of the Vlasov–Maxwell–Landau system on a three-torus is a uniform Maxwellian with
zero electric and constant magnetic field, under velocity decay and a polynomial bound on
the logarithmic gradient. That result covers one species and goes beyond RIGID.2 in
space. RIGID.1 to RIGID.3 cover several species at one position.

- **INV.1** [I1] Test LAND.3 with species indicators, $m_a\mathbf v$ and $m_a|\mathbf v|^2/2$.
  Obtain conservation of each species number and pairwise cancellation of momentum and
  energy transfer. *Needs* LAND.3.
- **INV.2** [I2] Test with $1+\log f_a$, with a proof of admissibility, to show that the
  entropy production is nonnegative. *Needs* LAND.3.
- **INV.3** [A2] Justify differentiation of $\sum_a\int f_a\log f_a$ in time. Finite
  entropy alone gives no control of its derivative. *Needs* INV.2.
- **RIGID.1** [I1] In dimension at least two prove that if every difference
  $\mathbf g(\mathbf v)-\mathbf g(\mathbf w)$ is a multiple of $\mathbf v-\mathbf w$, then
  $\mathbf g(\mathbf v)=\mathbf a+c\mathbf v$. *Needs* B1.
- **RIGID.2** [I2] For a positive smooth density of finite mass deduce from zero entropy
  production that it is a Maxwellian. *Needs* INV.2, RIGID.1.
- **RIGID.3** [I2] For several species with self-collisions and a connected interaction
  graph derive a common temperature and mean velocity, with independent densities.
  *Needs* RIGID.2.

RIGID.2 and RIGID.3 classify the velocity dependence at one point. Spatial uniformity
also uses the transport and field equations.

**Syntheses and textbooks.** [Villani (2002)](#ref-villani2002), entropy dissipation and
rigidity; [Helander and Sigmar (2002)](#ref-helandersigmar2002), species exchange laws.

**Original and research works.** [Landau (1936)](#ref-landau1936), Coulomb kernel;
[Ilin (2026)](#ref-ilin), formalized steady states.

### 18. Test particles, linearization and runaway electrons

For smooth rapidly decaying $f$ define
$h_R(\mathbf v)=\int f(\mathbf v')/|\mathbf v-\mathbf v'|\,d\mathbf v'$ and
$g_R(\mathbf v)=\int|\mathbf v-\mathbf v'|f(\mathbf v')\,d\mathbf v'$.

- **ROSEN.1** [A2] Prove $\Delta h_R=-4\pi f$ and $\Delta g_R=2h_R$, and identify the
  Hessian of $g_R$ with the diffusion tensor up to its prefactor. *Needs* B4.
- **ROSEN.2** [I2] Derive the friction and diffusion form of the test-particle operator.
  *Needs* ROSEN.1, LAND.3.
- **ROSEN.3** [I2] For a Maxwellian at rest prove
  $h_R=n\mathop{\mathrm{erf}}(v/v_t)/v$ and its limit at zero. Derive parallel and
  transverse diffusion, slowing down and their small- and large-speed limits.
  *Needs* ROSEN.1, MAXW.1.
- **ROSEN.4** [I2] From paired Maxwellian moments calculate momentum relaxation and
  temperature equilibration between species. Check that exchange stops at common velocity
  and temperature. *Needs* ROSEN.3.
- **LIN.1** [I2] With $f_s=M_s(1+\hat h_s)$ at a common equilibrium obtain a symmetric
  nonpositive form on $\bigoplus_sL^2(M_s\,d\mathbf v)$. *Needs* LAND.3.
- **LIN.2** [I2] Identify its kernel, of dimension $N+4$ for $N$ connected species.
  *Needs* LIN.1, RIGID.1.
- **LIN.3** [I2] For the Lorentz model $C_L=\frac12\nu_D(v)\Delta_{S^2}$ derive eigenvalues
  $-\nu_D(v)\ell(\ell+1)/2$ on spherical harmonics, describe the kernel of arbitrary
  radial functions and solve the driven first harmonic. *Needs* B5.
- **LIN.4** [A3] Establish the closed form and self-adjoint realization. *Needs* LIN.1, B12.
- **RUN.1** [I1] For an electron moving along a constant force $e|E|$ against a drag
  $C_{\rm dr}/v^2$, $C_{\rm dr}>0$, prove that speeds above $v_c=\sqrt{C_{\rm dr}/(e|E|)}$ increase and
  speeds below it decrease.
- **RUN.2** [I2] For the Maxwellian drag, proportional to
  $G_C(x)=[\mathop{\mathrm{erf}}x-x\mathop{\mathrm{erf}}'x]/(2x^2)$ with $x=v/v_t$, prove
  that a maximum exists and give a certified enclosure. The maximum defines the Dreicer
  field, above which the bulk cannot balance the force. State which collision partners are
  included in the prefactor. *Needs* ROSEN.3.
- **RUN.3** [I1] With relativistic momentum and drag $C_{\rm dr}/v^2$, $v<c$, prove that no
  electron runs away when $e|E|\le C_{\rm dr}/c^2$. This is the Connor–Hastie critical
  field in its simplest form. *Needs* RUN.1.
- **RUN.4** [P3] Derive the Dreicer generation rate and the avalanche growth rate.

**Syntheses and textbooks.** [Helander and Sigmar (2002)](#ref-helandersigmar2002), test
particles and pitch-angle scattering; [Balescu (1988)](#ref-balescu1988), linearized
kinetic theory.

**Original and research works.**
[Rosenbluth et al. (1957)](#ref-rosenbluthmacdonaldjudd1957), velocity-space potentials;
[Dreicer (1959)](#ref-dreicer), runaway threshold;
[Connor and Hastie (1975)](#ref-connorhastie), relativistic critical field.

### 19. Transport coefficients

- **VAR.1** [I1] For a positive definite collision matrix $\mathsf A$ show that
  $\mathsf A^{-1}b$ minimizes $\frac12\langle x,\mathsf Ax\rangle-\langle b,x\rangle$.
  Derive monotone bounds for $\langle b,\mathsf A^{-1}b\rangle$ as the trial space grows.
- **VAR.2** [I2] For $\mathsf M(B)^*=-\mathsf M(B)=\mathsf M(-B)$ prove invertibility of
  $\mathsf A+\mathsf M$, positivity of the symmetric response and transpose reciprocity
  under field reversal. A quadratic minimization alone loses the skew term. *Needs* B2.
- **VAR.3** [I2] For forces and fluxes of specified time-reversal parity derive
  $L_{ij}(B)=\epsilon_i\epsilon_jL_{ji}(-B)$. *Needs* VAR.2.
- **BASIS.1** [I2] Establish weighted Hermite and associated Laguerre orthogonality and the
  change to radial Sonine moments. *Needs* B5.
- **BASIS.2** [C3] Project the Chapman–Enskog and Grad equations separately and identify
  the systems when trial spaces, test spaces, orderings and eliminated moments agree.
  *Needs* BASIS.1, LIN.1.
- **TRANS.1** [I1] Classify linear maps on vectors that commute with rotations about
  $\mathbf b$ as
  $L_\parallel\mathbf b\mathbf b+L_\perp(\mathsf I-\mathbf b\mathbf b)+L_\wedge\mathbf b\times$.
  *Needs* B2.
- **TRANS.2** [I2] Decompose symmetric trace-free tensors into angular weights $0,1,2$ of
  dimensions $1,2,2$ and derive five real viscosity coefficients, separating dissipative
  from gyroviscous terms. *Needs* B2.
- **TRANS.3** [C3] Invert one named truncation for conductivity, thermal force,
  thermoelectric response and heat conduction. *Needs* BASIS.2, TRANS.1.
- **TRANS.4** [C2] Derive $\sigma_\parallel\propto T_e^{3/2}/(Z\log\Lambda_c)$ in the
  electron–ion Lorentz model and compare it with finite Sonine and Spitzer–Härm values in
  a common collision-time convention. The correction from electron–electron collisions
  itself depends on $Z$. *Needs* LIN.3.
- **CLASS.1** [I1] In a constant-frequency drag model derive parallel diffusion
  $T/(m\nu)$, perpendicular diffusion $T\nu/[m(\nu^2+\Omega^2)]$, the Hall response and the
  strong-field limit.
- **CLASS.2** [C2] Derive classical transport of an electron–ion pair from momentum
  exchange, obtain ambipolar particle fluxes and contrast them with CLASS.1.
  *Needs* HIER.2, INV.1.
- **CLASS.3** [C2] For a trace impurity of charge $Z$ in frictional equilibrium with
  hydrogenic ions at equal uniform temperature prove $n_Z/n_{Z0}=(n_i/n_{i0})^Z$. Show how
  a thermal force with a supplied coefficient changes the exponent balance when the
  temperature varies. *Needs* CLASS.2.

**Syntheses and textbooks.** [Braginskii (1965)](#ref-braginskii1965), magnetized
transport coefficients; [Zhdanov (2002)](#ref-zhdanov2002), multicomponent moments;
[de Groot and Mazur (1962)](#ref-degrootmazur1962), flux and force pairing;
[Fitzpatrick (2022)](#ref-fitzpatrick2022), Braginskii closure and its limits;
[Kulsrud (2005)](#ref-kulsrud2005), derivation of the Braginskii equations.

**Original and research works.** [Onsager (1931)](#ref-onsager1931), reciprocity;
[Casimir (1945)](#ref-casimir1945), time reversal;
[Spitzer and Härm (1953)](#ref-spitzerhaerm1953), conductivity;
[Ji and Held (2006)](#ref-jiheld2006), Coulomb moment matrices.

## Part V. Magnetized particle motion

### 20. Guiding centers and drift ordering

On a patch with potentials $\mathbf A,\phi$ and $B>0$ the leading guiding-center
Lagrangian is
$$
L_{\rm gc}=(q\mathbf A+mu_\parallel\mathbf b)\cdot\dot{\mathbf X}
+\frac mq\mu\dot\theta-H,\qquad H=\tfrac12mu_\parallel^2+\mu B+q\phi .
$$
The sign of the $\dot\theta$ term fixes the gyrophase. It gives $\dot\theta=+\Omega$, so
$\theta$ must increase in the direction of the actual rotation of GYRO.1, which is
clockwise about $\mathbf b$ for $q>0$. With $(\mathbf e_1,\mathbf e_2,\mathbf b)$ right
handed this is achieved by
$\mathbf v_\perp=-v_\perp(\sin\theta\,\mathbf e_1+\cos\theta\,\mathbf e_2)$. Put
$\mathbf B^*=\mathbf B+(mu_\parallel/q)\nabla\times\mathbf b$,
$B_\parallel^*=\mathbf b\cdot\mathbf B^*$ and
$\mathbf E^*=\mathbf E-(\mu/q)\nabla B-(mu_\parallel/q)\partial_t\mathbf b$.

- **GC.1** [I1] Verify the gyrophase convention against GYRO.1 in a uniform field.
  *Needs* GYRO.1.
- **GC.2** [I2] On $B_\parallel^*\ne0$ derive
  $$
  \dot{\mathbf X}=\frac{u_\parallel\mathbf B^*+\mathbf E^*\times\mathbf b}{B_\parallel^*},
  \qquad m\dot u_\parallel=\frac{q\mathbf E^*\cdot\mathbf B^*}{B_\parallel^*} .
  $$
  *Needs* B11.
- **GC.3** [I1] Prove exact conservation of the reduced $\mu$, and of $H$ for
  time-independent potentials. *Needs* GC.2.
- **GC.4** [I2] Prove the Liouville identity
  $\partial_tB_\parallel^*+\nabla_X\cdot(B_\parallel^*\dot{\mathbf X})+\partial_{u_\parallel}(B_\parallel^*\dot u_\parallel)=0$
  at fixed $\mu$. *Needs* GC.2.
- **DRIFT.1** [C2] In a weak-drift, slowly varying ordering extract the electric, gradient
  and curvature drifts
  $$
  \frac{\mathbf E\times\mathbf B}{B^2},\qquad
  \frac{\mu}{qB}\mathbf b\times\nabla B,\qquad
  \frac{mu_\parallel^2}{qB}\mathbf b\times(\mathbf b\cdot\nabla)\mathbf b .
  $$
  *Needs* GC.2.
- **DRIFT.2** [C2] Derive the polarization drift $m\dot{\mathbf E}_\perp/(qB^2)$ for
  uniform $\mathbf B$ and slowly varying uniform $\mathbf E_\perp$, controlling or averaging
  the free gyration. *Needs* GYRO.4.
- **DRIFT.3** [I2] Compare the ensemble guiding-center flux with the fluid diamagnetic flow
  by including magnetization. *Needs* DRIFT.1, HIER.2.
- **GC.5** [A3] Prove that the reduced dynamics approximates the Lorentz equation with an
  explicit error over a stated time. *Needs* GC.2, B11.

**Syntheses and textbooks.** [Cary and Brizard (2009)](#ref-carybrizard2009),
guiding-center Hamiltonian and ordering;
[Hazeltine and Waelbroeck (2004)](#ref-hazeltinewaelbroeck), drift ordering;
[White (2014)](#ref-white), guiding-center motion in toroidal fields.

**Original and research works.** [Littlejohn (1979)](#ref-littlejohn1979), noncanonical
Hamiltonian; [Littlejohn (1983)](#ref-littlejohn1983), variational equations.

### 21. Mirrors and adiabatic invariants

In a static magnetic well without electric field, with $\mathcal E$ and $\mu$ conserved,
motion along arclength $l$ is confined to $\mathcal E\ge\mu B(l)$.

*Library.* [PlasmaLean](#ref-gadgil) bounds the change in a single-passage bounce action
when the lengths of the sublevel sets of $B$ along a field line change, and treats the
first mirror points of particular stellarator field lines with certified bounds on their
actions and flight times.

- **BOUNCE.1** [I1] For equal bounding maxima prove trapping exactly when the pitch angle
  at field $B_0$ satisfies $\sin^2\theta_0>B_0/B_{\max}$. Classify equality separately.
  *Needs* GC.3.
- **BOUNCE.2** [A2] For two simple turning points prove that the bounce period $\tau_b$ is
  finite. *Needs* B3.
- **BOUNCE.3** [A2] For $J_b=2\int_{l_-}^{l_+}\sqrt{2m(\mathcal E-\mu B)}\,dl$ prove
  $\partial_{\mathcal E}J_b=\tau_b$. *Needs* BOUNCE.2.
- **BOUNCE.4** [A2] Treat the logarithmic divergence of $\tau_b$ at a separatrix and extend
  the results to the effective potential $\mu B+q\phi$. *Needs* BOUNCE.2.
- **ADIAB.1** [A3] For the Lorentz equation construct a corrected moment whose variation
  is uniformly small in $\rho/L$ over a specified time. Exact conservation inside the
  truncated model does not supply this. *Needs* B11.
- **ADIAB.2** [A3] For slowly varying wells prove approximate conservation of $J_b$ away
  from separatrices. *Needs* BOUNCE.3, B11.
- **MIRROR.1** [P3] Derive end losses of a mirror machine, including the Pastukhov estimate
  with a confining potential.

**Syntheses and textbooks.** [Northrop (1963)](#ref-northrop1963), mirror motion and
bounce action; [Cary and Brizard (2009)](#ref-carybrizard2009), adiabatic ordering.

**Original and research works.** [Kruskal (1962)](#ref-kruskal1962), nearly periodic
systems; [Pastukhov (1974)](#ref-pastukhov), mirror end losses.

### 22. Drift kinetics and gyrokinetics

- **DK.1** [I2] Prove the change-of-variables theorem for a time-dependent diffeomorphism
  of phase space and a transported density. *Needs* B11.
- **DK.2** [C3] Impose a guiding-center ordering, truncate and average over gyroangle.
  Derive the conservative drift-kinetic equation with Jacobian, sources and a collision
  model that is transformed explicitly. *Needs* DK.1, GC.4.
- **DK.3** [C2] Compare full-orbit and radially local forms and record the terms lost from
  the conservation laws. *Needs* DK.2.
- **GK.1** [I1] Show that gyroaveraging a plane wave multiplies it by
  $J_0(k_\perp v_\perp/\Omega)$.
- **GK.2** [I2] Show that the Maxwellian average of $J_0^2$ is $e^{-b_s}I_0(b_s)$ with
  $b_s=k_\perp^2(\rho_s^{\rm th})^2/2$, and prove positivity of the polarization operator.
  *Needs* GK.1, B6.
- **GK.3** [I2] For the electrostatic slab model at $k_\perp\rho^{\rm th}=O(1)$ derive the
  free-energy balance using adjoint gyroaverages. *Needs* GK.2.
- **GK.4** [P3] Derive electromagnetic gyrokinetics by near-identity Lie transforms of the
  particle one-form, with consistent polarization and magnetization.

**Syntheses and textbooks.** [Brizard and Hahm (2007)](#ref-brizardhahm2007),
gyrokinetic transformations and field equations;
[Krommes (2012)](#ref-krommes2012), gyrokinetic description of microturbulence;
[Scott (2021)](#ref-scott), gyrokinetic and gyrofluid theory, Vol. 2.

**Original and research works.** [Hazeltine (1973)](#ref-hazeltine1973), drift-kinetic
hierarchy; [Frieman and Chen (1982)](#ref-friemanchen), nonlinear gyrokinetic equation.

## Part VI. Magnetohydrodynamics

### 23. Dynamics, flux and energy

Ideal MHD combines mass continuity,
$\rho D_t\mathbf u=\mathbf J\times\mathbf B-\nabla p$, $D_t(p\rho^{-\gamma})=0$, the ideal
Ohm's law and the low-frequency field equations, with $D_t=\partial_t+\mathbf u\cdot\nabla$.

*Library.* Physlib has `FluidFlow` with its continuity equation, `CauchyFlow` with stress
and body force, the Euler equations, and isentropic thermodynamic flows. Formulate MHD as
a Cauchy flow with Lorentz force or magnetic stress, so that fluid results transfer. A
keyword search found no MHD in Physlib or PhyslibAlpha. Compare [Bekheet](#ref-bekheet).

- **IDEAL.1** [D2] Define ideal and resistive MHD on top of Physlib's fluid structures.
  *Needs* RED.2.
- **IDEAL.2** [I1] Resolve the Lorentz force into field-line tension and magnetic pressure,
  and write momentum balance with a symmetric stress. *Needs* CALC.1.
- **IDEAL.3** [I2] For $\rho>0$, $\gamma>1$ derive conservation of
  $\rho|\mathbf u|^2/2+p/(\gamma-1)+B^2/(2\mu_0)$ with kinetic, enthalpy and Poynting
  fluxes. With resistivity transfer $\eta J^2$ to internal energy. *Needs* IDEAL.1.
- **IDEAL.4** [X2] For constant density use
  $\mathbf z^\pm=\mathbf u\pm\mathbf B/\sqrt{\mu_0\rho}$ to construct exact travelling
  Alfvén disturbances of any amplitude with one constant Elsässer field and constant total
  pressure. *Needs* IDEAL.1.
- **FLUX.1** [I1] Derive $D_t(\mathbf B/\rho)=(\mathbf B/\rho)\cdot\nabla\mathbf u$.
  *Needs* IDEAL.1.
- **FLUX.2** [I2] For a smooth invertible flow $X_t$ prove
  $\mathbf B(t,X_t)=(DX_t)\mathbf B_0/\det DX_t$. *Needs* FLUX.1.
- **FLUX.3** [I2] Prove conservation of flux through a transported parametrized surface by
  the cofactor identity. *Needs* FLUX.2, B10.

**Reduced MHD.** A strong uniform guide field gives a closed model for two scalars. Write
$\mathbf B=B_0\mathbf e_z+\nabla\psi_z\times\mathbf e_z$,
$\mathbf u=\mathbf e_z\times\nabla\chi$, $w=\Delta_\perp\chi$,
$\mu_0J_z=-\Delta_\perp\psi_z$ and $[f,g]=f_xg_y-f_yg_x$. At constant density the equations
are
$$
\partial_t\psi_z+[\chi,\psi_z]+B_0\partial_z\chi=\frac\eta{\mu_0}\Delta_\perp\psi_z,\qquad
\rho(\partial_tw+[\chi,w])=B_0\partial_zJ_z-[\psi_z,J_z] .
$$

- **RMHD.1** [I1] Prove $\mathbf B\cdot\nabla f=B_0\partial_zf-[\psi_z,f]$ and
  $\mathbf u\cdot\nabla f=[\chi,f]$, and read off the meaning of each term.
- **RMHD.2** [I2] Prove that
  $\int(\rho|\nabla_\perp\chi|^2/2+|\nabla_\perp\psi_z|^2/(2\mu_0))$ is conserved for
  $\eta=0$ and decays through $\eta J_z^2$ otherwise. *Needs* RMHD.1.
- **RMHD.3** [I1] Recover the shear Alfvén wave $\omega^2=k_\parallel^2v_A^2$.
  *Needs* RMHD.1.
- **RMHD.4** [C3] Derive the model from MHD in an ordering with small $k_\parallel/k_\perp$
  and small perpendicular field. *Needs* IDEAL.1, SCALE.2.

**Syntheses and textbooks.** [Goedbloed et al. (2019)](#ref-goedbloedkeppenspoedts2019),
flux evolution and energy balance; [Freidberg (2014)](#ref-freidberg2014), ideal MHD;
[Kulsrud (2005)](#ref-kulsrud2005), magnetohydrodynamics and its conservation relations.

**Original and research works.** [Alfvén (1942)](#ref-alfven1942), waves in a conducting
fluid; [Elsasser (1950)](#ref-elsasser), velocity and magnetic field combinations;
[Strauss (1976)](#ref-strauss), reduced equations.

### 24. Helicity and relaxation

- **HEL.1** [I2] For $\mathbf B=\nabla\times\mathbf A$ with $\mathbf B\cdot\mathbf n=0$ on the
  boundary prove that $H_m=\int\mathbf A\cdot\mathbf B$ is invariant under single-valued
  gauges. Specify periods of the potentials on multiply connected domains.
- **HEL.2** [I2] Derive the helicity balance with boundary flux. With zero flux obtain
  $\dot H_m=-2\int\mathbf E\cdot\mathbf B=-2\int\eta\mathbf J\cdot\mathbf B$ in resistive MHD
  and conservation in ideal MHD. *Needs* HEL.1, RED.2.
- **HEL.3** [I2] For prescribed normal flux prove gauge invariance of the relative helicity
  $\int(\mathbf A+\mathbf A_r)\cdot(\mathbf B-\mathbf B_r)$, where $\mathbf B_r$ is solenoidal
  with the same normal component. *Needs* HEL.1.
- **HEL.4** [I2] Prove conservation of cross helicity $\int\mathbf u\cdot\mathbf B$ for
  barotropic ideal flow with both fields tangent at the wall. *Needs* IDEAL.1.
- **RELAX.1** [I2] Compute the first variations of magnetic energy and helicity and derive
  $\nabla\times\mathbf B=\lambda\mathbf B$ with constant $\lambda$ at a regular constrained
  critical point. *Needs* HEL.1.
- **RELAX.2** [P3] Prove existence of a minimizer. Taylor's hypothesis, that global
  helicity is approximately preserved while energy decays, is a physical assumption and
  stays a hypothesis.

**Syntheses and textbooks.** [Taylor (1986)](#ref-taylorreview), relaxation hypothesis;
[Wisconsin lectures on helicity](#ref-helicity), energy and helicity balances;
[Bellan (2006)](#ref-bellan), helicity and Woltjer–Taylor relaxation;
[Biskamp (2003)](#ref-biskamp2003), relaxation in turbulent flow.

**Original and research works.** [Woltjer (1958)](#ref-woltjer1958), constrained
variation; [Taylor (1974)](#ref-taylor1974), relaxation model;
[Berger and Field (1984)](#ref-bergerfield1984), open magnetic volumes;
[Finn and Antonsen (1985)](#ref-finnantonsen1985), relative helicity.

### 25. Static equilibrium and exact solutions

Static equilibrium means $\mathbf J\times\mathbf B=\nabla p$, hence
$\mathbf B\cdot\nabla p=\mathbf J\cdot\nabla p=0$. In axisymmetry choose a gauge with
$RA_\varphi=\psi$, so that
$$
\mathbf B=R^{-1}\nabla\psi\times\mathbf e_\varphi+R^{-1}F\mathbf e_\varphi ,\qquad
\Delta^*\psi=R\,\partial_R(R^{-1}\partial_R\psi)+\partial_Z^2\psi .
$$

*Library.* [Bekheet](#ref-bekheet) has a Grad–Shafranov module with a Solov'ev
profile. It verifies force balance for given formulas of the field and current in
cylindrical components. GS.1 and GS.2 derive these from the field and its curl.

- **GS.1** [I1] Compute divergence and curl of this field. *Needs* CALC.2.
- **GS.2** [I2] On regular connected level sets prove $p=p(\psi)$ and $F=F(\psi)$.
  *Needs* GS.1.
- **GS.3** [I1] Derive the Grad–Shafranov equation
  $\Delta^*\psi=-\mu_0R^2p'(\psi)-F(\psi)F'(\psi)$ and its converse for prescribed
  differentiable profiles. *Needs* GS.2.
- **GS.4** [X1] Use $\Delta^*R^4=8R^2$ and $\Delta^*Z^2=2$ to construct a Solov'ev family
  with affine $p$ and $F^2$. Check $F^2\ge0$ and regularity of its root. *Needs* GS.3.
- **GS.5** [I2] Derive the weak form with weight $1/R$ and show that GS.3 is the
  Euler–Lagrange equation of
  $\int[|\nabla\psi|^2/(2R)-\mu_0Rp(\psi)-F(\psi)^2/(2R)]\,dR\,dZ$. *Needs* GS.3.
- **GS.6** [D2] Define fixed-boundary and free-boundary problems and the X-point, where the
  flux coordinate degenerates. *Needs* GS.3.
- **SHIFT.1** [C2] For nearly circular surfaces with centers displaced by $\Delta_S(r)$ at
  large aspect ratio derive
  $$
  (rB_\theta^2\Delta_S')'=\frac r{R_0}(2\mu_0rp'-B_\theta^2)
  $$
  to first order. Show that for $p'\le0$ the centers of inner surfaces lie further out in $R$.
  *Needs* GS.3.
- **SHIFT.2** [C2] Derive the hoop force on a toroidal current ring and the vertical field
  that balances it,
  $$
  B_v=\frac{\mu_0I}{4\pi R_0}\Big(\log\frac{8R_0}a+\beta_p+\frac{l_i}2-\frac32\Big)
  $$
  in magnitude, with the definitions of poloidal beta and internal inductance stated.
  *Needs* SHIFT.1.
- **PINCH.1** [I1] Derive cylindrical balance
  $(p+(B_z^2+B_\theta^2)/(2\mu_0))'=-B_\theta^2/(\mu_0r)$ and the theta pinch with constant
  total pressure. *Needs* CALC.2.
- **PINCH.2** [X1] For the Bennett pinch take $x=r/a$, $n=n_0/(1+x^2)^2$,
  $B_\theta=2B_*x/(1+x^2)$ and $p=n(T_e+T_i)$. Determine $B_*$ and derive
  $\mu_0I^2=8\pi N_i(T_e+T_i)$ for ion line density $N_i$. *Needs* PINCH.1.
- **PINCH.3** [X1] For the Harris sheet verify $B_y=B_0\tanh(x/a)$ with
  $p=p_\infty+B_0^2\mathop{\mathrm{sech}}^2(x/a)/(2\mu_0)$.
- **PINCH.4** [X2] Construct the kinetic Harris equilibrium from energy and canonical
  momenta with compatible opposite drifts. *Needs* PINCH.3, CHAR.3, ORBIT.4.
- **PINCH.5** [X1] For the force-free Lundquist field verify $B_z=B_0J_0(\lambda r)$,
  $B_\theta=B_0J_1(\lambda r)$ and regularity on the axis. *Needs* CALC.2, B6.
- **VIR.1** [I2] Contract the position with
  $\mathsf T=(p+B^2/(2\mu_0))\mathsf I-\mathbf B\otimes\mathbf B/\mu_0$, whose trace is
  $3p+B^2/(2\mu_0)$, and prove the virial identity with boundary term
  $\int_{\partial V}\mathbf x\cdot\mathsf T\mathbf n\,dS$.
- **VIR.2** [I1] If the boundary term vanishes along an exhaustion of space and $p\ge0$,
  prove that the equilibrium is trivial. A confined plasma needs external currents.
  *Needs* VIR.1.

**Syntheses and textbooks.** [Freidberg (2014)](#ref-freidberg2014), pinch and
axisymmetric equilibria; [Shafranov (1966)](#ref-shafranov1966), toroidal equilibrium,
shift and vertical field; [Jardin (2010)](#ref-jardin), solution of the Grad–Shafranov
equation.

**Original and research works.** [Grad and Rubin (1958)](#ref-gradrubin1958),
equilibrium reduction; [Shafranov (1958)](#ref-shafranov1958), toroidal equation;
[Solov’ev (1968)](#ref-solovev1968), explicit equilibria;
[Bennett (1934)](#ref-bennett1934), cylindrical pinch; [Harris (1962)](#ref-harris),
planar sheet; [Lundquist (1950)](#ref-lundquist1950), force-free cylinder;
[Tummel et al. (2019)](#ref-tummel), Bennett profile application.

### 26. Ideal stability

At a static equilibrium define $\mathbf B_1=\nabla\times(\boldsymbol\xi\times\mathbf B)$,
$p_1=-\boldsymbol\xi\cdot\nabla p-\gamma p\nabla\cdot\boldsymbol\xi$ and the force operator
$$
\mathcal F\boldsymbol\xi=(\nabla\times\mathbf B_1)\times\mathbf B/\mu_0
+\mathbf J\times\mathbf B_1-\nabla p_1 ,\qquad
\delta W=-\tfrac12\int\boldsymbol\xi\cdot\mathcal F\boldsymbol\xi .
$$

- **ENERGY.1** [I1] Derive $\mathcal F$ by linearizing ideal MHD. *Needs* IDEAL.1.
- **ENERGY.2** [I3] For smooth displacements tangent to a rigid wall on which $\mathbf B$ is
  tangent prove symmetry of $\mathcal F$ by parts. *Needs* ENERGY.1.
- **ENERGY.3** [I1] Prove conservation of
  $\int\rho|\dot{\boldsymbol\xi}|^2/2+\delta W$ along $\rho\ddot{\boldsymbol\xi}=\mathcal F\boldsymbol\xi$.
  *Needs* ENERGY.2.
- **ENERGY.4** [I2] Resolve $\delta W$ into bending, magnetic and acoustic compression,
  current and pressure-gradient terms. *Needs* ENERGY.2.
- **ENERGY.5** [A2] Show by a virial argument that a trial displacement with $\delta W<0$
  starts solutions that grow without bound, when such solutions exist. *Needs* ENERGY.3.
- **ENERGY.6** [P3] Establish the spectral interpretation, which needs a domain for
  $\rho^{-1}\mathcal F$ in density-weighted space and a self-adjoint realization. Free
  boundaries add vacuum energy and interface terms.
- **KINK.1** [C2] Derive the $m=n=1$ external kink condition in the Kruskal–Shafranov model
  of a cylindrical column. Specify periodicity length, vacuum gap, wall position and
  current profile, and show how a wall changes the criterion $q_a<1$. *Needs* ENERGY.4.
- **SUYDAM.1** [A2] In a diffuse screw pinch use localized trials to prove instability when
  $p'+rB_z^2(q'/q)^2/(8\mu_0)<0$ at a regular resonant radius, with $q=q_{\rm saf}$. Leave
  the marginal case open. *Needs* ENERGY.4, B12.
- **BALLOON.1** [C3] Derive the $s$–$\alpha$ ballooning equation for high mode numbers at
  large aspect ratio and state what the ballooning transform assumes. *Needs* ENERGY.4.
- **BALLOON.2** [A2] For the $s$–$\alpha$ equation prove stability at $\alpha=0$, $s\ne0$, and
  give one certified unstable point. *Needs* BALLOON.1.
- **MERCIER.1** [P3] Derive the Mercier criterion in general toroidal geometry, with
  magnetic-well and geodesic-curvature contributions.

**Syntheses and textbooks.** [Freidberg (2014)](#ref-freidberg2014), displacement energy
and boundary terms; [Goedbloed et al. (2019)](#ref-goedbloedkeppenspoedts2019),
stability and spectra; [Kulsrud (2005)](#ref-kulsrud2005), energy principle;
[Jardin (2010)](#ref-jardin), ideal stability in flux coordinates.

**Original and research works.**
[Bernstein et al. (1958)](#ref-bernsteinfriemankruskalkulsrud1958), energy principle;
[Shafranov (1956)](#ref-shafranov1956), cylindrical stability;
[Suydam (1958)](#ref-suydam1958), local interchange; [Mercier (1960)](#ref-mercier1960),
toroidal criterion; [Connor, Hastie and Taylor (1978)](#ref-connorhastietaylor),
ballooning modes.

### 27. Anisotropic pressure

Take $\mathsf P=p_\perp\mathsf I+(p_\parallel-p_\perp)\mathbf b\otimes\mathbf b$. The
Chew–Goldberger–Low model conserves $p_\perp/(nB)$ and $p_\parallel B^2/n^3$ along the flow.

- **CGL.1** [I1] Derive the two pressure equations and the internal energy
  $p_\perp+p_\parallel/2$. *Needs* FLUX.1.
- **CGL.2** [I2] Derive the homogeneous wave polynomial and the firehose threshold
  $p_\parallel-p_\perp>B^2/\mu_0$ of the shear mode. *Needs* CGL.1.
- **CGL.3** [I2] With $A_p=p_\perp/p_\parallel$ and $\beta_\parallel=2\mu_0p_\parallel/B^2$
  derive the mirror threshold $1+A_p\beta_\parallel-A_p^2\beta_\parallel/6<0$ in the highly
  oblique limit, taken through nonzero $k_\parallel$. *Needs* CGL.2.
- **CGL.4** [C3] From the kinetic response of bi-Maxwellian ions with cold electrons derive
  the long-wavelength mirror threshold $A_p-1>1/\beta_\perp$. Contrast it with the CGL
  model, which needs $A_p>6$. *Needs* HOT.1.

**Syntheses and textbooks.** [Hunana et al. (2019)](#ref-hunana), comparison of fluid
and kinetic thresholds.

**Original and research works.** [Chew et al. (1956)](#ref-chewgoldbergerlow1956),
double-adiabatic dynamics.

### 28. Resistive layers, tearing and islands

- **SP.1** [I1] In a steady incompressible planar layer of half-length $L$ and
  half-thickness $\delta$ obtain $\delta/L=v_{\rm in}/v_A=S_L^{-1/2}$,
  $S_L=\mu_0Lv_A/\eta$, from $v_{\rm in}L=v_A\delta$ and $v_{\rm in}=\eta/(\mu_0\delta)$.
  Alfvénic outflow and uniform profiles are assumptions of the model.
- **SP.2** [A1] Bound the effect of multiplicative uncertainties in each balance.
  *Needs* SP.1.
- **TEAR.1** [X1] For the Harris sheet put $z=x/a$ and $K=|k|a>0$ and solve
  $y''-[K^2-2\mathop{\mathrm{sech}}^2z]y=0$ on each half-line by
  $y=e^{-K|z|}(K+\tanh|z|)$. Derive $a\Delta'=2(K^{-1}-K)$. *Needs* PINCH.3.
- **TEAR.2** [A2] State and prove when the one-sided derivatives that define $\Delta'$ exist
  for more general equilibria. *Needs* B12.
- **TEAR.3** [C2] Derive the outer equation from linearized reduced MHD. *Needs* RMHD.4.
- **TEAR.4** [C3] Derive the constant-flux inner matching law of Furth, Killeen and
  Rosenbluth with all scales restored. *Needs* TEAR.3.
- **TEAR.5** [C2] For a single-helicity island with constant perturbed flux derive
  Rutherford's algebraic growth $\dot w=C_R(\eta/\mu_0)\Delta'$ for the full width $w$, with
  $C_R$ given by an explicit flux-surface integral. *Needs* ISLAND.2, RMHD.1.
- **TEAR.6** [C2] Add a supplied bootstrap-current deficit inside the island and analyse the
  threshold width of the resulting neoclassical tearing model. *Needs* TEAR.5, BOOT.2.
- **SP.3** [P3] Treat the Petschek model and the plasmoid instability as separate projects.

**Syntheses and textbooks.** [Fitzpatrick on tearing](#ref-outer), outer matching for a
sheet pinch; [Goedbloed et al. (2019)](#ref-goedbloedkeppenspoedts2019), resistive MHD;
[Biskamp (2000)](#ref-biskamp2000), current sheets and resistive instabilities;
[Priest and Forbes (2000)](#ref-priestforbes), steady reconnection and tearing;
[White (2014)](#ref-white), resistive modes in a torus.

**Original and research works.** [Sweet (1958)](#ref-sweet1958), layer model;
[Parker (1957)](#ref-parker1957), reconnection scaling;
[Furth et al. (1963)](#ref-furthkilleenrosenbluth1963), tearing modes;
[Rutherford (1973)](#ref-rutherford), nonlinear island growth;
[Petschek (1964)](#ref-petschek1964), fast reconnection model;
[Loureiro et al. (2007)](#ref-loureiroschekochihincowley2007), current-sheet
instability.

## Part VII. Magnetic confinement

### 29. Flux surfaces and magnetic coordinates

Begin on an annulus of nested regular tori, away from the axis, islands and separatrices.
Use $2\pi$-periodic poloidal and toroidal angles $\theta,\zeta$ oriented so that
$\mathcal J^{-1}=\nabla\Phi\cdot(\nabla\theta\times\nabla\zeta)>0$. In straight-field-line
coordinates
$$
\mathbf B=\nabla\Phi\times\nabla\theta+\iota(\Phi)\nabla\zeta\times\nabla\Phi,\qquad
\mathbf B\cdot\nabla=\mathcal J^{-1}(\partial_\zeta+\iota\partial_\theta).
$$

*Library.* TauCeti has a coarea formula and a Riemannian divergence theorem for compact
support. See B10 for what is missing.

- **TORUS.1** [I1] Derive the two formulas above and $q_{\rm saf}=1/\iota$ where
  $\iota\ne0$.
- **TORUS.2** [I1] For the local potential $\mathbf A=\Phi\nabla\theta+\psi\nabla\zeta$ prove
  $d\psi/d\Phi=-\iota$, and check the sign against §25 by taking $\zeta=\varphi$. Supply
  translation lemmas for the opposite flux sign. *Needs* TORUS.1.
- **TORUS.3** [A2] Construct a local Clebsch chart at a regular point. Global
  straightening is a separate problem.
- **TORUS.4** [C1] Define the safety factor by a field-line integral in axisymmetry, derive
  $q_{\rm saf}\simeq rB_\varphi/(R_0B_\theta)$ for a circular large-aspect-ratio model and
  define the shear $\hat s=(r/q_{\rm saf})\,dq_{\rm saf}/dr$. *Needs* TORUS.1.
- **AVG.1** [D2] With enclosed volume $V$, $V'=\int\mathcal J\,d\theta\,d\zeta$, define
  $\langle f\rangle=\int f\mathcal J\,d\theta\,d\zeta/V'$ and relate it to the measure
  $dS/|\nabla\Phi|$.
- **AVG.2** [I1] Prove $\langle\mathbf B\cdot\nabla f\rangle=0$. *Needs* AVG.1, TORUS.1.
- **AVG.3** [I2] Prove
  $\langle\nabla\cdot\mathbf a\rangle=\frac1{V'}\frac d{d\Phi}(V'\langle\mathbf a\cdot\nabla\Phi\rangle)$.
  *Needs* AVG.1, B10.
- **AVG.4** [I2] Derive the conservation law for a moving flux label with its grid
  velocity. *Needs* AVG.3.

**Syntheses and textbooks.** [D’haeseleer (1991)](#ref-dhaeseleer1991), flux conventions
and Jacobians; [Boozer (2004)](#ref-boozer2004), magnetic surfaces;
[White (2014)](#ref-white), magnetic coordinates; [Jardin (2010)](#ref-jardin),
coordinates for a torus.

**Original and research works.** [Kruskal and Kulsrud (1958)](#ref-kruskalkulsrud1958),
toroidal equilibrium.

### 30. Magnetic differential equations

The equation $\mathbf B\cdot\nabla f=s$ becomes
$(\partial_\zeta+\iota\partial_\theta)f=g$ with $g=\mathcal Js$. A mode
$e^{i(m\theta+n\zeta)}$ is resonant when $n+m\iota=0$.

- **MDE.1** [I1] For Fourier polynomials prove solvability exactly when $g_{mn}=0$ at every
  resonance, and describe the kernel. *Needs* B9.
- **MDE.2** [X1] At $\iota=1$ show that $g=\sin(\theta-\zeta)$ has zero mean and a nonzero
  integral along some closed lines. Zero surface average does not suffice. *Needs* MDE.1.
- **MDE.3** [A2] On a rational surface with smooth data prove Newcomb's condition, that the
  integral of $g$ over every closed line vanishes, to be necessary and sufficient.
- **MDE.4** [A1] For irrational $\iota$ prove uniqueness up to a constant among continuous
  solutions.
- **MDE.5** [A2] Prove solvability with loss of regularity when
  $|n+m\iota|\ge c(1+|m|+|n|)^{-\tau}$ off zero. *Needs* B9.
- **MDE.6** [X3] Exhibit smooth data without a regular solution at a Liouville slope.
  *Needs* B9.
- **MDE.7** [A3] Give conditions under which solutions depend smoothly on the surface label
  across rational surfaces. Pointwise solvability does not imply this. *Needs* MDE.5.
- **ANGLES.1** [I2] For $\mathbf J\cdot\nabla\Phi=0$ construct Boozer angles with
  $\mathbf B=\beta_\Phi\nabla\Phi+I(\Phi)\nabla\theta_B+G(\Phi)\nabla\zeta_B$, assuming the
  required magnetic differential equation is solved. *Needs* TORUS.1.
- **ANGLES.2** [I1] Derive $\mathcal J_B=(G+\iota I)/B^2$. *Needs* ANGLES.1.
- **ANGLES.3** [A2] Prove that the Jacobian of the angle change stays nonzero and that the
  map has integer periods. *Needs* ANGLES.1.
- **ANGLES.4** [I2] Define Hamada coordinates by a flux-function Jacobian and state when
  field and current are straightened together. *Needs* MDE.5.

**Syntheses and textbooks.** [D’haeseleer (1991)](#ref-dhaeseleer1991), coordinate
transformations; [Helander (2014)](#ref-helander2014), three-dimensional field geometry.

**Original and research works.** [Newcomb (1959)](#ref-newcomb), closed-line
compatibility; [Hamada (1962)](#ref-hamada1962), equilibrium coordinates;
[Boozer (1981)](#ref-boozer1981), rational surfaces.

### 31. Tokamak orbits, islands and stochastic fields

*Library.* Physlib and TauCeti both have complete elliptic integrals, and TauCeti has
their asymptotics. Physlib's simple pendulum has a period formula in terms of them.

- **CAN.1** [I1] Prove conservation of $P_\varphi=mRv_\varphi+q_s\psi$ in axisymmetry.
  *Needs* ORBIT.4.
- **CAN.2** [I1] In static fields with $|\mathbf v|\le v_{\max}$ and $R\le R_{\max}$ obtain
  $|\psi-P_\varphi/q_s|\le m R_{\max}v_{\max}/|q_s|$, with the speed bound derived from
  energy and a lower bound on the potential. *Needs* CAN.1, ORBIT.2.
- **CAN.3** [I2] Add a distance-to-wall estimate to conclude confinement of collisionless
  orbits in an axisymmetric field. *Needs* CAN.2.
- **CAN.4** [I1] Prove conservation of the separate canonical momentum of the
  guiding-center Lagrangian. *Needs* GC.2.
- **BANANA.1** [I1] For $B=B_0/(1+\epsilon_a\cos\theta)$, $0<\epsilon_a<1$, classify
  passing, trapped and marginal orbits by $\lambda=\mu/\mathcal E$ at fixed kinetic energy.
  *Needs* BOUNCE.1.
- **BANANA.2** [C2] In a circular metric of leading order reduce bounce and transit times
  to complete elliptic integrals and find the deeply trapped and barely passing limits.
  *Needs* BANANA.1, B3.
- **BANANA.3** [C2] Away from the separatrix prove the two-sided bounds
  $\Delta_b\asymp|q_{\rm saf}|\rho^{\rm th}/\sqrt{\epsilon_a}$ and
  $\omega_b\asymp\sqrt{\epsilon_a}\,v_t/(|q_{\rm saf}|R_0)$. State full or half width.
  *Needs* BANANA.2, CAN.4.
- **BANANA.4** [C3] Compute toroidal precession from bounce-averaged magnetic and electric
  drifts. *Needs* BANANA.2, DRIFT.1.
- **ISLAND.1** [I2] With toroidal angle as time show that field lines form a Hamiltonian
  system and that the return map preserves flux. *Needs* TORUS.2.
- **ISLAND.2** [I1] For $H=ax^2/2-b\cos\alpha$, $a,b>0$, prove that the full separatrix width
  is $4\sqrt{b/a}$ and translate it to a radial width.
- **ISLAND.3** [C2] Reduce a single helical perturbation near a simple rational surface to
  this pendulum. *Needs* ISLAND.1, ISLAND.2.
- **CHAOS.1** [D1] For two neighbouring island chains define the Chirikov parameter as the
  sum of the half-widths divided by the distance between resonances. The criterion that
  overlap destroys the surfaces in between is a heuristic and is not a target.
  *Needs* ISLAND.3.
- **CHAOS.2** [C2] Given a field-line diffusion coefficient $D_m$, defined by
  $\langle(\Delta r)^2\rangle=2D_ml$, derive collisionless radial transport
  $D=D_m|v_\parallel|$ for particles that follow the lines, and its Maxwellian average
  $D_mv_t/\sqrt\pi$. *Needs* MAXW.1.
- **CHAOS.3** [P3] Prove persistence of surfaces under small perturbation (KAM theory) or
  derive a quasilinear $D_m$ from a spectrum of perturbations.

**Syntheses and textbooks.** [Helander and Sigmar (2002)](#ref-helandersigmar2002),
trapping and banana widths; [Boozer (2004)](#ref-boozer2004), field-line dynamics;
[White (2014)](#ref-white), orbits in a torus; [Balescu (2005)](#ref-balescu2005),
diffusion in a stochastic magnetic field.

**Original and research works.** [Littlejohn (1983)](#ref-littlejohn1983), reduced
canonical momentum; [Galeev and Sagdeev (1968)](#ref-galeevsagdeev1968), toroidal orbit
transport; [Chirikov (1979)](#ref-chirikov), resonance overlap;
[Rechester and Rosenbluth (1978)](#ref-rechester), transport in stochastic fields.

### 32. Stellarator geometry and orbit confinement

*Library.* [PlasmaLean](#ref-gadgil) takes the design of a stellarator as its aim. It proves
rotational transform without plasma current on certified nested tori of Dommaschk and
rational vacuum fields, with bounds on quasi-axisymmetry, and confinement of guiding-centre
orbits in a certified flux tube over a finite time. Omnigenity in its sense is still open
there.

- **QS.1** [D1] For coprime integers $M,N$, not both zero, define quasisymmetry by
  $B=\mathcal B(\Phi,M\theta_B-N\zeta_B)$ and name the quasi-axisymmetric, quasi-helical
  and quasi-poloidal cases. Show that a single helicity restricts the Fourier modes.
  *Needs* ANGLES.2.
- **QS.2** [I2] On surfaces with $M\iota\ne N$ derive
  $(\mathbf B\times\nabla\Phi)\cdot\nabla B=F_{QS}(\Phi)\,\mathbf B\cdot\nabla B$. Treat the
  exceptional surfaces and constant field strength separately. *Needs* QS.1.
- **QS.3** [I2] Derive the triple-product condition
  $(\nabla\Phi\times\nabla B)\cdot\nabla(\mathbf B\cdot\nabla B)=0$. *Needs* QS.1.
- **QS.4** [A3] Prove converses of QS.2 and QS.3, specifying regularity, tangency of the
  current, connectedness of the contours and winding. *Needs* QS.2, QS.3.
- **QS.5** [I2] Show that the guiding-center equations in Boozer coordinates depend on
  angle only through $B$, so quasisymmetry gives a conserved momentum.
  *Needs* QS.1, GC.2.
- **OMNI.1** [C2] With electrostatic potential constant on a surface express $J_b$ as a
  function of surface, field-line label, energy and $\mu$, and relate its label derivative
  to the radial drift integrated over a bounce. *Needs* BOUNCE.3, DRIFT.1.
- **OMNI.2** [I2] Define omnigenity by independence of $J_b$ from the field line and prove
  that quasisymmetry implies it. *Needs* OMNI.1, QS.5.
- **OMNI.3** [X3] Construct an omnigenous field that is not quasisymmetric, with its exact
  regularity at the extrema. *Needs* OMNI.2.
- **OMNI.4** [A3] Prove the result of Cary and Shasharina that an analytic omnigenous field
  strength is quasisymmetric, under their hypotheses. This explains the limited regularity
  in OMNI.3. *Needs* OMNI.2.
- **OMNI.5** [X2] Compare a simple ripple well, whose trapped orbits drift radially, with an
  axisymmetric banana. *Needs* BANANA.1.
- **AXIS.1** [P3] Develop the expansion of quasisymmetric equilibria near the magnetic
  axis.

Zero orbit-averaged drift differs from zero instantaneous drift and from zero collisional
transport.

**Syntheses and textbooks.** [Helander (2014)](#ref-helander2014), stellarator
confinement and orbit averages; [Kikuchi et al. (2012)](#ref-kikuchi), helical
confinement concepts.

**Original and research works.** [Boozer (1983)](#ref-boozer1983), guiding-center motion
in field-strength coordinates; [Nührenberg and Zille (1988)](#ref-nuhrenberg), first
quasi-helical configurations; [Cary and Shasharina (1997a)](#ref-caryshasharina1997),
omnigenity; [Cary and Shasharina (1997b)](#ref-caryshasharinapop), omnigenity in detail;
[Landreman and Catto (2012)](#ref-landremancatto2012), generalized symmetry;
[Rodríguez et al. (2020)](#ref-rodriguezhelanderbhattacharjee2020), quasisymmetry
conditions; [Rodríguez, Paul and Bhattacharjee (2022)](#ref-measures), tests for
approximate symmetry; [Garren and Boozer (1991)](#ref-garrenboozer), near-axis
expansion; [Landreman and Sengupta (2018)](#ref-landremansengupta), direct near-axis
construction.

### 33. Neoclassical transport

- **PS.1** [I1] For static scalar pressure and $\mathbf J_\perp=\mathbf B\times\nabla p/B^2$
  derive $\mathbf B\cdot\nabla(J_\parallel/B)=-\nabla\cdot\mathbf J_\perp$.
- **PS.2** [I2] Where the kernel consists of flux functions define the Pfirsch–Schlüter
  current by $\langle J_\parallel B\rangle=0$ and compute it in axisymmetry.
  *Needs* PS.1, MDE.1, AVG.2, GS.2.
- **PS.3** [C2] In a stated collisional closure derive the geometric factor containing
  $\langle B^2\rangle\langle B^{-2}\rangle-1$ and the enhancement $1+2q_{\rm saf}^2$ of the
  corresponding particle diffusion in the circular limit. Current continuity alone gives
  no diffusivity. *Needs* PS.2, CLASS.2.
- **TRAP.1** [I1] Compare the local trapped fraction $\sqrt{1-B/B_{\max}}$ of an isotropic
  distribution with
  $$
  f_t=1-\tfrac34\langle B^2\rangle\int_0^{1/B_{\max}}
  \frac{\lambda\,d\lambda}{\langle\sqrt{1-\lambda B}\rangle}.
  $$
  Prove invariance of $f_t$ under rescaling of $B$ and $f_t=0$ for constant $B$.
  *Needs* AVG.1.
- **TRAP.2** [A3] For the circular geometry of §31 with a specified surface measure prove
  that $f_t/\sqrt{\epsilon_a}$ has a limit, and enclose it. The rounded value in the
  literature is $1.46$. *Needs* TRAP.1, B3.
- **NEO.1** [D2] Define particle, energy and conductive heat fluxes through a surface as
  moments of the radial guiding-center velocity, with Jacobian and enthalpy subtraction.
  *Needs* DK.2, AVG.1.
- **NEO.2** [C1] With $\nu_*=\nu|q_{\rm saf}|R_0/(\epsilon_a^{3/2}v_t)$ compare the detrapping
  time $\epsilon_a/\nu$ with the bounce time, and derive the random-walk estimate
  $D_b\asymp q_{\rm saf}^2(\rho^{\rm th})^2\nu/\epsilon_a^{3/2}$. *Needs* BANANA.3.
- **NEO.3** [C3] Derive the banana limit from the bounce-averaged equation with a
  pitch-angle operator and compare it with NEO.2. *Needs* NEO.1, LIN.3, TRAP.1.
- **NEO.4** [C3] Derive the plateau and collisional limits from their own equations.
  *Needs* NEO.1, PS.3.
- **NEO.5** [C2] Derive the Ware pinch of trapped particles from canonical momentum in an
  inductive field, keeping the sign of the poloidal field. *Needs* CAN.4, BANANA.1.
- **NEO.6** [C2] For a heavy trace impurity derive its neoclassical flux as a sum of a
  density-gradient pinch, scaled by charge, and a temperature-gradient term, with
  coefficients supplied. State the sign conditions for accumulation and for temperature
  screening. *Needs* CLASS.3.
- **BOOT.1** [C3] Solve a specified bounce-averaged system with momentum restoration and
  split $\langle J_\parallel B\rangle$ into a conductive part and responses to pressure and
  temperature gradients. *Needs* NEO.3.
- **BOOT.2** [C2] Identify the bootstrap part and its dependence on $f_t$, and relate it to
  the Ware pinch by reciprocity. Fitted bootstrap formulas are separate relations with
  domains of validity. *Needs* BOOT.1, NEO.5, VAR.3.
- **AMB.1** [I1] Derive flux-surface charge balance and distinguish a root
  $\sum_sq_s\Gamma_s(E_r)=0$ from ambipolarity that holds for every $E_r$. *Needs* AVG.3.
- **AMB.2** [C2] In axisymmetry derive intrinsic ambipolarity to leading order from
  toroidal momentum balance, specifying sources, boundary torques and collision model.
  *Needs* AMB.1, BAL.6.
- **AMB.3** [A1] For continuous model fluxes prove existence of a root by a sign change and
  classify the stability of several roots under a stated polarization equation.
  *Needs* AMB.1.
- **AMB.4** [C3] For trapped particles with nonzero mean radial drift derive the $1/\nu$
  regime and identify when precession invalidates it. *Needs* OMNI.1, LIN.3.

**Syntheses and textbooks.** [Helander and Sigmar (2002)](#ref-helandersigmar2002),
transport regimes and effective trapping;
[Hinton and Hazeltine (1976)](#ref-hintonhazeltine1976), toroidal kinetic theory;
[Hirshman and Sigmar (1981)](#ref-hirshman), impurities and the moment approach;
[Fitzpatrick on neoclassical transport](#ref-neo), orbit transport and inward pinch;
[Wesson (2011)](#ref-wesson), neoclassical transport in tokamaks.

**Original and research works.**
[Pfirsch and Schlüter (1962)](#ref-pfirschschlueter1962), collisional flows;
[Galeev and Sagdeev (1968)](#ref-galeevsagdeev1968), low-collisionality transport;
[Ware (1970)](#ref-ware), inductive pinch;
[Bickerton et al. (1971)](#ref-bickertonconnortaylor1971), bootstrap current;
[Helander (2001)](#ref-helanderion), effective trapped fraction and ion flow.

## Part VIII. Drift waves and turbulence

### 34. Drift-wave models

On a dimensionless periodic plane put $[f,g]=f_xg_y-f_yg_x$.

- **DW.1** [C1] In a slab with $\mathbf B=B_0\mathbf e_z$,
  $L_n^{-1}=-\partial_x\log n_0>0$ and constant $T_e$ derive the electron diamagnetic
  frequency $\omega_*=k_yT_e/(eB_0L_n)$.
- **DW.2** [C2] With Boltzmann electrons, cold ions and ion polarization derive
  $\omega=\omega_*/(1+k_\perp^2\rho_{\rm snd}^2)$, where
  $\rho_{\rm snd}=\sqrt{T_e/m_i}/|\Omega_i|$. *Needs* DW.1, DRIFT.2.
- **DW.3** [I1] Prove that the divergence of the diamagnetic particle flux vanishes for
  scalar pressure in a uniform field.
- **HM.1** [I1] For $w=\Delta\phi-\phi$ and $\partial_tw+[\phi,w]-\kappa_n\partial_y\phi=0$
  prove the cyclic integral identity of the bracket and conservation of
  $\int(|\nabla\phi|^2+\phi^2)/2$ and $\int w^2/2$.
- **HM.2** [I1] Derive the linear dispersion relation and compare it with DW.2.
  *Needs* HM.1.
- **HM.3** [I2] Prove that an orthogonal Fourier–Galerkin truncation conserves both
  invariants. *Needs* HM.1.
- **HM.4** [I1] Find how the invariants change when the zonal average is removed from the
  electron response. *Needs* HM.1, ZONAL.1.
- **HM.5** [C2] Derive the Hasegawa–Mima equation from the two-fluid model in a stated
  ordering and note the rotating-fluid (Charney) analogue. *Needs* DW.2, SCALE.2.
- **HW.1** [I1] With $D=\partial_t+[\phi,\cdot]$, $D\Delta\phi=\alpha(\phi-\tilde n)$ and
  $D\tilde n=\alpha(\phi-\tilde n)-\kappa_n\partial_y\phi$ derive the energy source
  $-\kappa_n\int\tilde n\,\partial_y\phi$ and the sink $-\alpha\int(\tilde n-\phi)^2$.
- **HW.2** [I2] Find the two-field dispersion polynomial and prove growth in a stated
  range of parameters. *Needs* HW.1.
- **HW.3** [C2] Examine the limit $\alpha\to\infty$ for nonzonal modes. *Needs* HW.2, HM.1.

**Syntheses and textbooks.** [Horton (1999)](#ref-horton), drift-wave mechanisms;
[Diamond, Itoh and Itoh (2010)](#ref-diamond), reduced turbulence models;
[Horton (2018)](#ref-horton2018), mechanisms for drift waves;
[Diamond et al. (2005)](#ref-zonalreview), generation of zonal flows;
[Scott (2021)](#ref-scott), fluid drift turbulence, Vol. 1.

**Original and research works.** [Hasegawa and Mima (1978)](#ref-hm), potential
vorticity; [Wakatani and Hasegawa (1984)](#ref-hw), collisional two-field dynamics.

### 35. Nonlinear transfer, shear and microinstabilities

- **ZONAL.1** [I1] Define the periodic $y$ average as a projection and derive the mean-flow
  equation driven by the Reynolds stress. Prove that exchange with the fluctuations cancels
  in the total energy. *Needs* HM.1.
- **ZONAL.2** [I2] For three modes with two positive quadratic invariants bound the
  permitted transfers. A cascade needs further hypotheses on spectra, forcing and
  dissipation. *Needs* HM.3.
- **SHEAR.1** [I1] For a scalar with diffusivity $D$ advected by the flow $\sigma x$ in the
  $y$ direction solve a plane wave exactly. Its radial wavenumber is
  $k_x(t)=k_{x0}-\sigma k_yt$, and for $k_{x0}=0$ its amplitude decays as
  $\exp[-Dk_y^2(t+\sigma^2t^3/3)]$. The cubic term shows enhanced decorrelation by shear.
- **SHEAR.2** [C1] State the comparison of shearing rate and linear growth rate, used to
  estimate suppression of turbulence, as a closure with its assumptions. *Needs* SHEAR.1.
- **QL.1** [I1] For $\partial_tf=\partial_v(\mathcal D\,\partial_vf)$, $\mathcal D\ge0$, prove
  $\frac d{dt}\int G(f)\,dv=-\int G''(f)\mathcal D|\partial_vf|^2\,dv\le0$ for convex $G$ under
  zero boundary flux and decay.
- **QL.2** [A2] Characterize zero dissipation and prove flattening on an interval of strict
  diffusion. *Needs* QL.1.
- **QL.3** [C2] Couple the particles to a wave spectrum with matching resonance weights and
  derive conservation of total momentum and energy. *Needs* QL.1, WAVE.2.
- **MICRO.1** [C2] Derive a local ion-temperature-gradient mode from stated density,
  parallel-flow and temperature equations, identify the curvature drive and find the
  threshold in that closure. *Needs* HIER.5, DRIFT.1.
- **MICRO.2** [C3] In a separate trapped-electron model retain bounce-averaged precession
  and collisions. *Needs* BANANA.4.
- **MICRO.3** [I2] Derive the injection of gyrokinetic free energy by background gradients
  and express it through particle and heat fluxes. *Needs* GK.3.

**Syntheses and textbooks.** [Diamond, Itoh and Itoh (2010)](#ref-diamond), wave
kinetics and nonlinear transfer; [Horton (1999)](#ref-horton), instabilities and
transport; [Balescu (2005)](#ref-balescu2005), quasilinear theory and zonal flows;
[Horton (2018)](#ref-horton2018), temperature-gradient instabilities;
[Diamond et al. (2005)](#ref-zonalreview), zonal flows and shear;
[Krommes (2012)](#ref-krommes2012), gyrokinetic microturbulence.

**Original and research works.** [Drummond and Pines (1962)](#ref-drummondpines1962),
quasilinear relaxation; [Vedenov et al. (1962)](#ref-vedenovvelikhovsagdeev1962),
quasilinear theory; [Biglari et al. (1990)](#ref-biglari), shear suppression;
[Plunk et al. (2010)](#ref-plunk), gyrokinetic invariants.

## Part IX. Fusion energy and exhaust

### 36. Reaction rates and fuel composition

- **RATE.1** [I2] For independent Maxwellians of common mean velocity and temperature show
  that the relative velocity is Maxwellian with the reduced mass $m_r$. With two
  temperatures add the component variances. *Needs* MAXW.1, B5.
- **RATE.2** [I2] For a nonnegative measurable cross section with finite weighted integral
  derive
  $$
  \langle\sigma v\rangle(T)=\sqrt{\frac8{\pi m_r}}\,T^{-3/2}
  \int_0^\infty\sigma(\mathcal E)\,\mathcal E\,e^{-\mathcal E/T}\,d\mathcal E .
  $$
  *Needs* RATE.1.
- **RATE.3** [X1] Evaluate it for constant and power-law cross sections. *Needs* RATE.2.
- **RATE.4** [A2] Establish positivity, comparison bounds and differentiation in $T$ under a
  dominating envelope. *Needs* RATE.2.
- **RATE.5** [A2] Propagate bounds on the cross section to the reactivity. A fit has units, a
  validity interval and a stated treatment of tails, and gives no certified error outside
  its data. *Needs* RATE.4.
- **FUEL.1** [I1] Count reactions as $n_an_b\langle\sigma v\rangle/(1+\delta_{ab})$ and show
  that equal parts of D and T maximize the rate at fixed fuel density.
- **FUEL.2** [I1] With $n_e=\sum_iZ_in_i$ and $Z_{\rm eff}=\sum_iZ_i^2n_i/n_e$ derive fuel
  dilution by ash and impurities at fixed $n_e$, and $Z_{\rm eff}\ge1$ for integral positive
  charges. *Needs* FUEL.1.
- **FUEL.3** [I2] Couple depletion, injection, ash production and exhaust and prove charge
  and particle balance. *Needs* FUEL.1.

**Syntheses and textbooks.** [Freidberg (2007)](#ref-fusion), reaction averages and fuel
mixtures; [Atzeni and Meyer-ter-Vehn (2004)](#ref-atzeni), thermal burn models.

**Original and research works.** [Bosch and Hale (1992)](#ref-bosch), cross-section and
reactivity fits.

### 37. Power balance, gain and confinement requirements

Distinguish the total energy per reaction $E_f$, the part carried by charged products and
the part $E_h$ actually deposited. For D–T this separates alpha heating from neutron power.

- **POWER.1** [D1] Define fusion power, deposited power and thermal energy
  $W=\frac32\int(n_eT_e+\sum_in_iT_i)\,dV$. Track energetic-particle energy separately and
  keep auxiliary, Ohmic and particle sources explicit.
- **POWER.2** [I1] Add the electron and ion power equations and prove that their exchange
  term cancels. *Needs* POWER.1.
- **POWER.3** [D1] Define a nonrelativistic optically thin bremsstrahlung density
  $C_{\rm br}Z_{\rm eff}n_e^2\sqrt{T_e}$ with a stated Gaunt factor. Line radiation and
  synchrotron loss need their own closures.
- **LAWSON.1** [I1] Take a uniform equimolar D–T plasma at common $T$ with
  $n=n_e=n_D+n_T$ and $W/V=3nT$. Let $\tau_E=W/P_{\rm tr}$ count transport only, let
  $n^2L_{\rm rad}(T)$ be the radiated density and let $Q=P_f/P_{\rm ext}$. Allowing at most
  $P_f/Q_0$ of external heating, prove that the available power can balance the losses
  exactly when
  $$
  D_Q(T)=\tfrac14\langle\sigma v\rangle(T)\Big(E_h+\frac{E_f}{Q_0}\Big)-L_{\rm rad}(T)>0,
  \qquad n\tau_E\ge\frac{3T}{D_Q(T)} .
  $$
  *Needs* POWER.1, FUEL.1.
- **LAWSON.2** [I1] Derive the ignition condition directly at zero external power, and the
  triple-product form. Treat $D_Q\le0$ explicitly. *Needs* LAWSON.1.
- **LAWSON.3** [I1] Translate to the convention $\tau_E=W/(P_{\rm tr}+P_{\rm rad})$ without
  double counting. Distinguish plasma gain, scientific breakeven and net electricity.
  *Needs* LAWSON.1.
- **BURN.1** [A1] In a scalar energy equation at fixed density characterize equilibria and
  their thermal stability, including the temperature dependence of confinement.
  *Needs* POWER.2.
- **BURN.2** [I1] At fixed pressure compare the optimum of $\langle\sigma v\rangle/T^2$ with
  that of $\langle\sigma v\rangle$. *Needs* RATE.4.
- **BURN.3** [I1] Bound the power density by a beta limit through
  $p=\beta B^2/(2\mu_0)$. The $B^4$ scaling requires fixed temperature, composition and
  beta. *Needs* BURN.2.
- **BURN.4** [A2] Linearize a two-temperature model with a separate ash residence time.
  *Needs* BURN.1, FUEL.3.

**Comparison with inertial confinement.** The same reaction and energy accounting applies
to a pulse. Radiation hydrodynamics and implosion dynamics lie outside the scope.

- **PULSE.1** [I1] For a uniform sphere of fixed mass show that the areal density scales as
  $R^{-2}$ with its radius $R$.
- **PULSE.2** [I1] In an equimolar pulse of constant volume and reactivity solve
  $\dot n_D=-\langle\sigma v\rangle n_D^2$ and derive the burnt fraction. Compare the pulse
  length and a model disassembly time with the magnetic $\tau_E$. *Needs* FUEL.1.

**Syntheses and textbooks.** [Wurzel and Hsu (2022)](#ref-wurzel), gain and confinement
conventions; [Freidberg (2007)](#ref-fusion), reactor power balance;
[Atzeni and Meyer-ter-Vehn (2004)](#ref-atzeni), spherical compression and burn.

**Original and research works.** [Lawson (1957)](#ref-lawson), confinement criterion;
[Nuckolls et al. (1972)](#ref-nuckolls), laser-driven compression.

### 38. Fast particles and heating

- **FAST.1** [I2] For slowing down by $\dot v=-(v^3+v_c^3)/(\tau_sv^2)$, an isotropic source of
  rate $S_0$ at $v_b$ and a sink at $v_0<v_b$ derive
  $f=S_0\tau_s/[4\pi(v^3+v_c^3)]$ for $v_0<v<v_b$. Verify the source jump and the outgoing
  flux.
- **FAST.2** [I1] Derive the slowing-down time as a logarithm. *Needs* FAST.1.
- **FAST.3** [I2] Partition the deposited energy between electrons and ions, including the
  residual energy at $v_0$. *Needs* FAST.1.
- **FAST.4** [C2] Derive the drag law from ROSEN.3 for speeds between the ion and electron
  thermal speeds, and test the neglect of velocity diffusion. *Needs* ROSEN.3.
- **HEAT.1** [I1] Derive the resonance $\omega-k_\parallel v_\parallel=j\Omega_s$ from the
  phase along an unperturbed orbit, with Landau resonance at $j=0$. *Needs* GYRO.2.
- **HEAT.2** [I2] For relativistic electrons replace it by
  $\gamma\omega-k_\parallel p_\parallel/m_e=j\Omega_e$ with rest-mass $\Omega_e$. Show that
  the resonant set in momentum space is an ellipse, parabola or hyperbola for
  $|ck_\parallel/\omega|$ below, equal to or above one, with the empty and degenerate cases
  listed. Electron cyclotron heating at nearly perpendicular propagation needs this form.
  *Needs* HEAT.1.
- **HEAT.3** [C2] Connect absorbed wave power to a heating profile. *Needs* WAVE.3.
- **HEAT.4** [C2] In a linear response model separate driven from induced return current,
  and relate a prescribed beam source to momentum and heating. *Needs* LIN.3.
- **HEAT.5** [C2] Express resonance of energetic particles in a torus through transit, bounce
  and precession harmonics. Resonance alone does not fix the sign of energy transfer.
  *Needs* BANANA.4.
- **HEAT.6** [P3] Derive the Alfvén continuum and the gap produced by toroidal coupling.

**Syntheses and textbooks.** [Freidberg (2007)](#ref-fusion), heating and energetic
particles; [Fisch (1987)](#ref-fisch), current drive; [Stix (1992)](#ref-stix1992), wave
absorption; [Bornatici et al. (1983)](#ref-bornatici), electron cyclotron emission and
absorption; [Kikuchi et al. (2012)](#ref-kikuchi), heating by beams, alpha particles and
waves.

**Original and research works.** [Gaffey (1976)](#ref-gaffey), slowing-down
distribution; [Wilkie et al. (2015)](#ref-wilkie), alpha slowing-down approximation.

### 39. Radial profiles, current and confinement time

- **PROFILE.1** [I2] On fixed nested surfaces prove
  $\partial_t(V'\bar u)+\partial_\Phi(V'\Gamma_u)=V'\bar S$ for the surface-averaged volume
  density $\bar u$, the flux $\Gamma_u=\langle\boldsymbol\Gamma\cdot\nabla\Phi\rangle$ and
  averaged source $\bar S$. *Needs* AVG.3.
- **PROFILE.2** [I1] Integrate to the global balance with zero flux on the axis and derive
  the steady outward heat flux. *Needs* PROFILE.1.
- **PROFILE.3** [I2] Prove dissipation for a positive diffusivity with insulating boundary.
  *Needs* PROFILE.1.
- **PROFILE.4** [X1] Verify the circular solution with constant diffusivity and uniform
  source. *Needs* PROFILE.2.
- **PROFILE.5** [I1] Compare $\int n_Dn_T\langle\sigma v\rangle\,dV$ with the product of
  averages by an exact covariance decomposition, and define profile factors for LAWSON.1.
  *Needs* RATE.2.
- **PROFILE.6** [X1] Test profile factors on the unbounded Bennett column of PINCH.2 with
  ion density $n_i=n_0/(1+r^2/a^2)^2$, equal D and T parts and uniform temperature. Prove
  $$
  N_i=\pi a^2n_0,\qquad \int n_i^2\,dA=\frac{\pi a^2n_0^2}3,\qquad
  \frac{P_f}{\rm length}=\frac{E_f\langle\sigma v\rangle N_i^2}{12\pi a^2} .
  $$
  Radius $b$ contributes the fraction $1-(1+b^2/a^2)^{-3}$. This is an exercise in units and
  weighting and makes no claim of a stable burning pinch. *Needs* PINCH.2, FUEL.1.
- **CURRENT.1** [I2] In a straight resistive cylinder derive diffusion of poloidal field with
  loop voltage and noninductive source, on the time scale $\mu_0a^2/\eta$. *Needs* RED.2.
- **CURRENT.2** [I1] Relate enclosed current to safety factor and shear. *Needs* TORUS.4.
- **CURRENT.3** [I1] Split the current into inductive, bootstrap and driven parts and state
  the constraint for a fully noninductive tokamak. For a stellarator keep the transform
  produced by external coils when the net current vanishes. *Needs* BOOT.2.
- **SCALING.1** [I1] Define a power-law confinement fit with coefficients, units and
  calibration domain as data. Prove its logarithmic sensitivities and propagate intervals.
- **SCALING.2** [I1] When the fit contains the loss power solve the implicit steady balance
  and treat the exceptional exponents. *Needs* SCALING.1, POWER.2.
- **LIMITS.1** [D1] Define the Troyon beta limit $\beta_{\max}\propto I/(aB)$ and the
  Greenwald density limit $n\propto I/(\pi a^2)$ as supplied empirical relations with units
  and calibration domain. Derive their consequences for BURN.3 and SCALING.2 only.

**Syntheses and textbooks.** [Freidberg (2007)](#ref-fusion), profile transport and
heating; [Fisch (1987)](#ref-fisch), noninductive current;
[Wurzel and Hsu (2022)](#ref-wurzel), profile effects on gain;
[Greenwald (2002)](#ref-greenwald), density limits; [Wesson (2011)](#ref-wesson),
tokamak transport and confinement; [Jardin (2010)](#ref-jardin), transport in
axisymmetric geometry.

**Original and research works.** [Bennett (1934)](#ref-bennett1934), pinch line-density
relation; [Bickerton et al. (1971)](#ref-bickertonconnortaylor1971), self-generated
current; [Troyon et al. (1984)](#ref-troyon), beta limit.

### 40. Open field lines, sheaths and exhaust

For the planar sheath take singly charged cold ions entering at $u_0>0$ and Boltzmann
electrons, with $x=-e\phi/T_e$, $M_0=u_0/\sqrt{T_e/m_i}$ and length in units of
$\lambda_{De}$.

- **BOHM.1** [I1] Derive $n_i/n_0=(1+2x/M_0^2)^{-1/2}$, $n_e/n_0=e^{-x}$ and the first
  integral
  $$
  \tfrac12(x')^2=M_0^2\big(\sqrt{1+2x/M_0^2}-1\big)+e^{-x}-1 .
  $$
- **BOHM.2** [I1] Prove that $M_0\ge1$ is necessary near $x=0$ and that the right side is
  positive for $x>0$ when $M_0\ge1$, with leading term $x^3/3$ at equality. *Needs* BOHM.1.
- **BOHM.3** [A2] Construct a monotone profile by quadrature to a prescribed wall drop. Show
  that the field-free edge lies at infinite distance, since zero data at a regular point
  give the trivial solution. *Needs* BOHM.2.
- **BOHM.4** [C2] Derive warm-fluid and kinetic entry criteria, with convergence of the
  inverse normal-velocity moment as a hypothesis. *Needs* BOHM.2.
- **WALL.1** [I1] Derive the one-sided Maxwellian flux over a potential barrier and the
  floating-wall potential without emission. *Needs* MAXW.1.
- **WALL.2** [I1] For a planar vacuum gap with zero injection speed and zero emitter field
  derive the Child–Langmuir current
  $\frac{4\epsilon_0}9\sqrt{2|q|/m}\,\mathcal V^{3/2}/d^2$ for voltage drop $\mathcal V$ and
  gap $d$, treating the emitter by a one-sided limit.
- **SOL.1** [I1] On a thin open flux tube derive area expansion from conserved magnetic flux.
- **SOL.2** [I1] For constant $q_\parallel=-\kappa_0T^{5/2}\partial_lT$ over length
  $L_\parallel$ derive
  $T_u^{7/2}-T_t^{7/2}=7q_\parallel L_\parallel/(2\kappa_0)$ between upstream and target.
- **SOL.3** [C2] Close the two-point model with momentum balance and a sheath transmission
  factor. Distinguish power crossing the separatrix, power reaching the target and surface
  load with incidence angle. *Needs* SOL.2, BOHM.2.
- **SOL.4** [I2] Include variable area and distributed radiation by integrating the total
  flux. *Needs* SOL.1, SOL.2.
- **SOL.5** [P3] Model recycling, ionization cost and a radiation front. A conduction-only
  two-point model cannot predict detachment.

**Syntheses and textbooks.** [Riemann (1991)](#ref-riemann1991), sheath entry and
matching; [Franklin (2003)](#ref-franklin2003), joining of plasma and sheath;
[Robertson (2013)](#ref-robertson2013), fluid and kinetic sheath models;
[Hartwig and Podpaly (2014)](#ref-mit), parallel heat conduction;
[Fundamenski (2005)](#ref-fundamenski), limits of the parallel heat flux;
[Stangeby (2000)](#ref-stangeby), sheaths, scrape-off layer and divertor;
[Kikuchi et al. (2012)](#ref-kikuchi), plasma–wall interactions.

**Original and research works.** [Bohm (1949)](#ref-bohm1949), ion entry condition;
[Child (1911)](#ref-child1911), space-charge-limited flow;
[Langmuir (1913)](#ref-langmuir1913), vacuum diode.

## Appendix A. Libraries and mathematical developments

### A.0. What the libraries already provide

This inventory is based on source and keyword searches in the versions that the project uses.
These are Mathlib and Physlib `v4.37.1` and TauCeti `v4.37.0`.
A missing match is provisional, since a result may be phrased in other terms. Recheck before
implementing a gap.

**Physlib.**

- `SpaceAndTime`. Types for space and time, gradient, divergence, curl and Laplacian,
  including the identities for the divergence of a curl, the curl of a gradient and the
  curl of a curl, existence of potentials, distributional versions, and time derivatives
  of cross products.
- `Electromagnetism`. Electric and magnetic fields, scalar and vector potentials, gauge
  transformations, field Lagrangian and Hamiltonian, and
  `ThreeDimension.MaxwellEquations` with Gauss's laws, Ampère's law and Faraday's law.
- `FluidDynamics`. Fluid flows, continuity, momentum, Cauchy stress, Euler and
  Navier–Stokes equations, Bernoulli's theorem and isentropic flow.
- `ClassicalMechanics`. Lagrangian systems, first variation, total time derivatives,
  Hamiltonian systems, Poisson brackets, phase space and the simple pendulum.
- `StatisticalMechanics` and `Thermodynamics`. Boltzmann constant, canonical and
  microcanonical ensembles, temperature and ideal gas.
- `Relativity`. Lorentz group, tensors, proper time and four-velocities.
- `Units`. Dimensional quantities, SI units and the electron volt.
- `Mathematics`. Complete elliptic integral of the first kind, distributions and
  variational calculus.

**PhyslibAlpha.** Charged particles with the Lorentz force and their energy laws, velocity
distributions with their moments, charge conservation on a box from Maxwell's equations,
central forces, the Newtonian potential, Liouville integrability, moment maps for affine
symplectic actions, Laguerre-type polynomials, and copies of selected TauCeti modules under
`PhyslibAlpha/Mathematics/TauCeti/`. The first two are contributions from this project.

**Not found in Physlib or PhyslibAlpha by keyword.** Vlasov equation, Maxwellian
distribution with a temperature, Poynting's theorem, cyclotron motion, Debye shielding,
Grad–Shafranov equation and magnetohydrodynamics.

**TauCeti and Mathlib.** Relevant modules are named under B1 to B12.

The entries B1 to B12 describe the mathematics that the targets need. A note *In this project*
names the modules of `Alpha/Mathematics/` that treat an entry, or the physics modules where the
argument is part of an application. The notes do not claim that an entry is complete.

### A.1. Finite-dimensional geometry and linear algebra

**B1. Parallel differences (§17).** For a vector space of dimension at least two classify
maps that take each difference into its own span. Prove the affine form algebraically by
comparing noncollinear triples and using an auxiliary point for collinear pairs. Then prove
a continuous almost-everywhere variant, keeping the diagonal and the support of the weight
explicit.

*In this project.* `ForMathlib/ParallelIncrements` and `ForMathlib/ParallelIncrementsFamily`.

**B2. Rotations and constrained inverses (§19).** Compute the commutant of the stabilizer
of a unit vector on vectors and on symmetric trace-free endomorphisms, with orthogonal
weight projectors and quarter-turn operators. Combine it with projected solves for
$\mathsf A+\mathsf M$, with $\mathsf A$ positive on a constraint complement and $\mathsf M$
skew. Prove reciprocity, Schur-complement identities and nested-subspace bounds.

*In this project.* `ForMathlib/SkewResponse`, `ForMathlib/GalerkinBound` and
`ForMathlib/MomentRelaxation`. The commutant on symmetric trace-free matrices is in
`Alpha/Plasma/Transport/ViscosityCoefficients`.

### A.2. Kernels and weighted integrals

**B3. Abel inversion and moving endpoints (§§9, 21, 31, 33).** Prove composition of the
half-integral with itself on a finite interval under absolute integrability, then
inversion almost everywhere and in a continuous version. For wells with simple endpoints
factor $\mathcal E-U(l)=(l-l_-)(l_+-l)h(\mathcal E,l)$ with $h>0$ and use a fixed interval
of integration. Prove differentiation in the parameter and a logarithmic asymptotic near a
nondegenerate separatrix. TauCeti's `Analysis.SpecialFunctions.EllipticIntegral` modules
supply special cases.

*In this project.* `ForMathlib/AbelTransform`, `ForMathlib/AbelSublevel`,
`ForMathlib/InverseSqrtIntegral` and `ForMathlib/AnalyticMaximum`.

**B4. Three-dimensional kernels (§§7, 16, 18).** Reuse
`TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian`,
`WeakSolution` and `Hessian` for the Newtonian kernel. The additional targets are the
screened kernel $e^{-\kappa|x|}/(4\pi|x|)$, the distributional Hessian of $|x|$ and
convolution with rapidly decaying data. For paired singular integrals prove Fubini,
exchange symmetry and integration by parts against polynomial and logarithmic tests.

*In this project.* `ForMathlib/NewtonPotential` for rapidly decaying data. The screened kernel
as a distribution is in `Alpha/Electromagnetism/PointParticle/ScreenedPotential/`, and the
potentials of the Landau operator are in `Alpha/Plasma/Collisions/RosenbluthPotentials`.

**B5. Gaussian and angular bases (§§18, 19, 36).** The multivariate Hermite basis is in
`TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis`. Develop the conversion to
radial associated Laguerre polynomials times harmonic tensors with all constants. Relate
harmonic polynomials from `TauCeti.RingTheory.MvPolynomial.Harmonic` to the spherical
Laplacian and its eigenvalues. For two Gaussian measures prove the change to barycentric
and relative coordinates, including unequal variances, where independence needs proof.

*In this project.* `SpecialFunctions/SoninePolynomial` and `SpecialFunctions/SonineMoments` for the
associated Laguerre polynomials. The relative velocity of two Maxwellians is in
`Alpha/KineticTheory/Maxwellian/RelativeVelocity`.

### A.3. Complex and Fourier analysis

**B6. Error functions and Bessel functions (§§12, 15, 22, 25).** TauCeti's
`Analysis.SpecialFunctions.Dawson` has the entire function $\mathcal D$ with
`hasDerivAt_dawson` and `differentiable_dawson`. Together with the exponential it gives
$Z$ and its differential equation without further dependencies. Needed beyond these are the
Cauchy integral, the power series and the asymptotic expansions of $Z$. Mathlib's
`Analysis.SpecialFunctions.Bessel` has complex $J_\nu$, and TauCeti's
`Analysis.SpecialFunctions.Bessel.I` has real $I_\nu$ with derivatives, recurrences and circle
integrals for integer order. Needed are Gaussian products and sum rules.

*In this project.* The modules `SpecialFunctions/PlasmaDispersion…` treat $Z$, with its Cauchy
integral in `PlasmaDispersionFunction`. The modules `SpecialFunctions/BesselJ…` and
`SpecialFunctions/BesselWeight…` treat the Bessel functions.

**B7. Boundary values and zero counts (§§12, 14).** TauCeti's
`Analysis.Hyperfunction.Plemelj` proves a distributional jump with compact support. Needed
are pointwise one-sided limits of Cauchy integrals for smooth decaying densities with
locally uniform convergence. For zero counts use
`TauCeti.argumentPrinciple_windingNumber_of_analyticOnNhd` from
`TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple`. The passage from a bounded contour
to a limiting real curve needs control of zeros near the contour and a signed count of
crossings.

*In this project.* `ForMathlib/CauchyIntegralFourier`, `ForMathlib/CauchyKernel`,
`ForMathlib/HalfPlaneRealValues` and `ForMathlib/HalfPlaneRootCount`, and
`SpecialFunctions/PlasmaDispersionBoundary` for the Gaussian.

**B8. Exponentially small root displacement (§13).** For a parameterized holomorphic
equation with an approximately real simple root prove a quantitative local zero theorem,
uniform in a shrinking complex neighborhood. Separate the algebraic real displacement from
the exponentially small transverse one. The error must be small relative to the transverse
term.

*In this project.* `ForMathlib/QuantitativeZero` and `SpecialFunctions/PlasmaDispersionRoot`.

**B9. Directional derivatives on a torus (§30).** Starting with
`Mathlib.Analysis.Fourier.AddCircleMulti` build a modewise inverse of
$\partial_\zeta+\iota\partial_\theta$ modulo resonances. Prove first the finite criterion
and the closed-orbit theorem, then loss of regularity under a Diophantine inequality, then
an obstruction at a Liouville slope.

*In this project.* `ForMathlib/TorusTransport`, `ForMathlib/RationalTransport`,
`ForMathlib/TorusSmallDivisor`, `ForMathlib/LiouvilleTransport` and `ForMathlib/TorusShear`.

### A.4. Geometric calculus and evolution

**B10. Moving surfaces and foliations (§§23, 29, 39).** Use
`TauCeti.Geometry.Manifold.Riemannian.Curl` and
`TauCeti.MeasureTheory.Function.Coarea.Integral`. The Riemannian `DivergenceTheorem` is for
compact support without boundary and has no wall term. Develop the translation to Physlib's
vector fields on `Space`, the cofactor formula for moving parametrized surfaces and flux
integration on a regular shell. A periodic coordinate chart gives a useful first theorem
for AVG.3 and needs no existence theorem for global charts.

*In this project.* `ForMathlib/PiolaIdentity` and `ForMathlib/FlowCarriedField`. The
surface average of a divergence in a periodic chart, also for moving surfaces, is in
`Alpha/Plasma/MagneticSurface/SurfaceDivergence`.

**B11. Hamiltonian reduction and averaging (§§20 to 22).** Give coordinate lemmas for an
invertible skew two-form, its volume density and the time-dependent continuity equation.
Reuse Physlib's results on total time derivatives and Hamiltonian systems where they fit a
Lagrangian linear in the velocities. Longer-term targets are averaging over many periods
with explicit errors and near-identity transformations with controlled remainder.

*In this project.* `ForMathlib/VolumePreservingFlow` and `ForMathlib/PlaneRotationAverage`.

**B12. Forms, spectra and stability (§§14, 18, 26, 28).** Separate identities by parts from
existence of closed operator domains. For weighted vector fields with normal boundary
conditions identify density of smooth trials, closability and bounds that represent a
semibounded form by a self-adjoint operator. For singular one-dimensional outer equations
establish one-sided matching and error estimates for localized trial functions.

*In this project.* `ForMathlib/ClosedForm` and `ForMathlib/WeakGradient`.

## References

Start with the syntheses and textbooks for the model, conventions and derivation, and
credit the original papers for the physical ideas and results. When a derivation follows a
later treatment, cite that treatment as well. Each work appears once, under its principal
subject, and the reading lists link to it across subjects. Some research works are listed
for a useful calculation and are not the first source of the result.

The bibliographic data of journal entries that show a DOI have been compared with Crossref.
The other entries have not been checked in this way, and every equation number or page needs a check
before it is cited in Lean.

### I. Foundations

**Syntheses and textbooks**

- <a id="ref-bellan"></a>P. M. Bellan, *Fundamentals of Plasma Physics*, Cambridge University Press, 2006. [doi:10.1017/CBO9780511807183](https://doi.org/10.1017/CBO9780511807183)
- <a id="ref-nrl"></a>A. Beresnyak, [NRL Plasma Formulary](https://www.nrl.navy.mil/ppd/content/nrl-plasma-formulary), Naval Research Laboratory, 2023.
- <a id="ref-chapmancowling1970"></a>S. Chapman and T. G. Cowling, *The Mathematical Theory of Non-Uniform Gases*, 3rd ed., Cambridge, 1970.
- <a id="ref-fitzpatrick2022"></a>R. Fitzpatrick, *Plasma Physics: An Introduction*, 2nd ed., CRC Press, 2022.
- <a id="ref-gurnett"></a>D. A. Gurnett and A. Bhattacharjee, [Introduction to Plasma Physics with Space, Laboratory and Astrophysical Applications](https://www.cambridge.org/core/books/abs/introduction-to-plasma-physics/introduction/FC2E1099BFAF49B264BEB782B31E0A98), second edition, Cambridge University Press (2017).
- <a id="ref-hazeltinewaelbroeck"></a>R. D. Hazeltine and F. L. Waelbroeck, *The Framework of Plasma Physics*, Westview Press, 2004.
- <a id="ref-jackson1999"></a>J. D. Jackson, *Classical Electrodynamics*, 3rd ed., Wiley, 1999.
- <a id="ref-kralltrivelpiece1973"></a>N. A. Krall and A. W. Trivelpiece, *Principles of Plasma Physics*, McGraw-Hill, 1973.
- <a id="ref-kulsrud2005"></a>R. M. Kulsrud, *Plasma Physics for Astrophysics*, Princeton University Press, 2005.
- <a id="ref-landaulifshitz1975"></a>L. D. Landau and E. M. Lifshitz, *The Classical Theory of Fields*, 4th ed., Pergamon, 1975.

**Original and research works**

- <a id="ref-grad1949"></a>H. Grad, “On the kinetic theory of rarefied gases,” *Comm. Pure Appl. Math.* **2**, 331 (1949). [doi:10.1002/cpa.3160020403](https://doi.org/10.1002/cpa.3160020403)
- <a id="ref-hall"></a>E. H. Hall, [On a new action of the magnet on electric currents](https://www.jstor.org/stable/2369245), *American Journal of Mathematics* **2** (1879).
- <a id="ref-jeans1915"></a>J. H. Jeans, “On the theory of star-streaming and the structure of the universe,” *Mon. Not. R. Astron. Soc.* **76**, 70 (1915). [doi:10.1093/mnras/76.2.70](https://doi.org/10.1093/mnras/76.2.70)
- <a id="ref-lienard1898"></a>A. Liénard, “Champ électrique et magnétique produit par une charge électrique concentrée en un point et animée d'un mouvement quelconque,” *L'Éclairage Électrique* **16**, 5 (1898).
- <a id="ref-lorentz"></a>H. A. Lorentz, [The Theory of Electrons and Its Applications to the Phenomena of Light and Radiant Heat](https://books.google.com/books?id=3aomAAAAMAAJ) (1909).
- <a id="ref-maxwell"></a>J. C. Maxwell, “Illustrations of the dynamical theory of gases,” Part I, *Philosophical Magazine* (1860).
- <a id="ref-poynting"></a>J. H. Poynting, [On the transfer of energy in the electromagnetic field](https://en.wikisource.org/wiki/On_the_Transfer_of_Energy_in_the_Electromagnetic_Field), *Philosophical Transactions of the Royal Society of London* **175** (1884).
- <a id="ref-vlasov"></a>A. A. Vlasov, “On the vibration properties of an electron gas,” *Zh. Eksp. Teor. Fiz.* **8**, 291 (1938).

### II. Electrostatic equilibria and elementary modes

**Syntheses and textbooks**

- <a id="ref-davidson1972"></a>R. C. Davidson, *Methods in Nonlinear Plasma Theory*, Academic Press, 1972.
- <a id="ref-nicholson1983"></a>D. R. Nicholson, *Introduction to Plasma Theory*, Wiley, 1983.

**Original and research works**

- <a id="ref-bernsteingreenekruskal1957"></a>I. B. Bernstein, J. M. Greene, and M. D. Kruskal, “Exact nonlinear plasma oscillations,” *Phys. Rev.* **108**, 546 (1957). [doi:10.1103/PhysRev.108.546](https://doi.org/10.1103/PhysRev.108.546)
- <a id="ref-bohmgross1949a"></a>D. Bohm and E. P. Gross, “Theory of plasma oscillations. A. Origin of medium-like behavior,” *Phys. Rev.* **75**, 1851 (1949). [doi:10.1103/PhysRev.75.1851](https://doi.org/10.1103/PhysRev.75.1851)
- <a id="ref-bohmgross1949b"></a>D. Bohm and E. P. Gross, “Theory of plasma oscillations. B. Excitation and damping of oscillations,” *Phys. Rev.* **75**, 1864 (1949). [doi:10.1103/PhysRev.75.1864](https://doi.org/10.1103/PhysRev.75.1864)
- <a id="ref-debyehueckel1923"></a>P. Debye and E. Hückel, “Zur Theorie der Elektrolyte,” *Phys. Z.* **24**, 185 (1923).

### III. Waves and collisionless stability

**Syntheses and textbooks**

- <a id="ref-allisbuchsbaumbers1963"></a>W. P. Allis, S. J. Buchsbaum, and A. Bers, *Waves in Anisotropic Plasmas*, MIT Press, 1963.
- <a id="ref-cold"></a>R. Fitzpatrick, [Cold-Plasma Dispersion Relation](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node65.html), lecture notes.
- <a id="ref-damp"></a>R. Fitzpatrick, [Landau Damping](https://farside.ph.utexas.edu/teaching/plasma/lectures1/node90.html), lecture notes.
- <a id="ref-friedconte1961"></a>B. D. Fried and S. D. Conte, *The Plasma Dispersion Function*, Academic Press, 1961.
- <a id="ref-holmmarsdenratiuweinstein1985"></a>D. D. Holm, J. E. Marsden, T. Ratiu, and A. Weinstein, “Nonlinear stability of fluid and plasma equilibria,” *Phys. Rep.* **123**, 1 (1985). [doi:10.1016/0370-1573(85)90028-6](https://doi.org/10.1016/0370-1573%2885%2990028-6)
- <a id="ref-stix1992"></a>T. H. Stix, *Waves in Plasmas*, American Institute of Physics, 1992.
- <a id="ref-swanson2003"></a>D. G. Swanson, *Plasma Waves*, 2nd ed., Institute of Physics, 2003.
- <a id="ref-tracy"></a>E. R. Tracy, A. J. Brizard, A. S. Richardson, and A. N. Kaufman, *Ray Tracing and Beyond: Phase Space Methods in Plasma Wave Theory*, Cambridge University Press, 2014. [doi:10.1017/CBO9780511667565](https://doi.org/10.1017/CBO9780511667565)

**Original and research works**

- <a id="ref-alfven1942"></a>H. Alfvén, “Existence of electromagnetic-hydrodynamic waves,” *Nature* **150**, 405 (1942). [doi:10.1038/150405d0](https://doi.org/10.1038/150405d0)
- <a id="ref-appleton1932"></a>E. V. Appleton, “Wireless studies of the ionosphere,” *J. Inst. Electr. Eng.* **71**, 642 (1932). [doi:10.1049/jiee-1.1932.0144](https://doi.org/10.1049/jiee-1.1932.0144)
- <a id="ref-bernstein1958"></a>I. B. Bernstein, “Waves in a plasma in a magnetic field,” *Phys. Rev.* **109**, 10 (1958). [doi:10.1103/PhysRev.109.10](https://doi.org/10.1103/PhysRev.109.10)
- <a id="ref-friedrichskranzer1958"></a>K. O. Friedrichs and H. Kranzer, “Notes on magneto-hydrodynamics. VIII. Nonlinear wave motion,” Courant Institute report NYO-6486, 1958.
- <a id="ref-gardner1963"></a>C. S. Gardner, “Bound on the energy available from a plasma,” *Phys. Fluids* **6**, 839 (1963). [doi:10.1063/1.1706823](https://doi.org/10.1063/1.1706823)
- <a id="ref-hartree1931"></a>D. R. Hartree, “The propagation of electromagnetic waves in a refracting medium in a magnetic field,” *Proc. Camb. Phil. Soc.* **27**, 143 (1931). [doi:10.1017/S0305004100009440](https://doi.org/10.1017/S0305004100009440)
- <a id="ref-landau1946"></a>L. D. Landau, “On the vibrations of the electronic plasma,” *J. Phys. (USSR)* **10**, 25 (1946).
- <a id="ref-mouhotvillani2011"></a>C. Mouhot and C. Villani, “On Landau damping,” *Acta Math.* **207**, 29 (2011). [doi:10.1007/s11511-011-0068-9](https://doi.org/10.1007/s11511-011-0068-9)
- <a id="ref-penrose1960"></a>O. Penrose, “Electrostatic instabilities of a uniform non-Maxwellian plasma,” *Phys. Fluids* **3**, 258 (1960). [doi:10.1063/1.1706024](https://doi.org/10.1063/1.1706024)
- <a id="ref-weibel1959"></a>E. S. Weibel, “Spontaneously growing transverse waves in a plasma due to an anisotropic velocity distribution,” *Phys. Rev. Lett.* **2**, 83 (1959). [doi:10.1103/PhysRevLett.2.83](https://doi.org/10.1103/PhysRevLett.2.83)

### IV. Collisions and transport

**Syntheses and textbooks**

- <a id="ref-balescu1988"></a>R. Balescu, *Transport Processes in Plasmas*, Vols. 1–2, North-Holland, 1988.
- <a id="ref-braginskii1965"></a>S. I. Braginskii, “Transport processes in a plasma,” in *Reviews of Plasma Physics*, Vol. 1, ed. M. A. Leontovich, Consultants Bureau, 1965, pp. 205–311.
- <a id="ref-degrootmazur1962"></a>S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics*, North-Holland, 1962.
- <a id="ref-villani2002"></a>C. Villani, “A review of mathematical topics in collisional kinetic theory,” in *Handbook of Mathematical Fluid Dynamics*, Vol. 1, North-Holland, 2002, pp. 71–305.
- <a id="ref-zhdanov2002"></a>V. M. Zhdanov, *Transport Processes in Multicomponent Plasma*, Taylor & Francis, 2002.

**Original and research works**

- <a id="ref-balescu60"></a>R. Balescu, “Irreversible processes in ionized gases,” *Phys. Fluids* **3**, 52 (1960). [doi:10.1063/1.1706002](https://doi.org/10.1063/1.1706002)
- <a id="ref-casimir1945"></a>H. B. G. Casimir, “On Onsager's principle of microscopic reversibility,” *Rev. Mod. Phys.* **17**, 343 (1945). [doi:10.1103/RevModPhys.17.343](https://doi.org/10.1103/RevModPhys.17.343)
- <a id="ref-connorhastie"></a>J. W. Connor and R. J. Hastie, “Relativistic limitations on runaway electrons,” *Nucl. Fusion* **15**, 415 (1975). [doi:10.1088/0029-5515/15/3/007](https://doi.org/10.1088/0029-5515/15/3/007)
- <a id="ref-dreicer"></a>H. Dreicer, “Electron and ion runaway in a fully ionized gas. I,” *Phys. Rev.* **115**, 238 (1959). [doi:10.1103/PhysRev.115.238](https://doi.org/10.1103/PhysRev.115.238)
- <a id="ref-jiheld2006"></a>J.-Y. Ji and E. D. Held, “Exact linearized Coulomb collision operator in the moment expansion,” *Phys. Plasmas* **13**, 102103 (2006). [doi:10.1063/1.2356320](https://doi.org/10.1063/1.2356320)
- <a id="ref-landau1936"></a>L. D. Landau, “The kinetic equation in the case of Coulomb interaction,” *Phys. Z. Sowjetunion* **10**, 154 (1936).
- <a id="ref-lenard"></a>A. Lenard, “On Bogoliubov's kinetic equation for a spatially homogeneous plasma,” *Ann. Phys.* **10**, 390 (1960). [doi:10.1016/0003-4916(60)90003-8](https://doi.org/10.1016/0003-4916%2860%2990003-8)
- <a id="ref-onsager1931"></a>L. Onsager, “Reciprocal relations in irreversible processes. I,” *Phys. Rev.* **37**, 405 (1931). [doi:10.1103/PhysRev.37.405](https://doi.org/10.1103/PhysRev.37.405)
- <a id="ref-rosenbluthmacdonaldjudd1957"></a>M. N. Rosenbluth, W. M. MacDonald, and D. L. Judd, “Fokker–Planck equation for an inverse-square force,” *Phys. Rev.* **107**, 1 (1957). [doi:10.1103/PhysRev.107.1](https://doi.org/10.1103/PhysRev.107.1)
- <a id="ref-spitzerhaerm1953"></a>L. Spitzer, Jr. and R. Härm, “Transport phenomena in a completely ionized gas,” *Phys. Rev.* **89**, 977 (1953). [doi:10.1103/PhysRev.89.977](https://doi.org/10.1103/PhysRev.89.977)

### V. Magnetized particle motion

**Syntheses and textbooks**

- <a id="ref-brizardhahm2007"></a>A. J. Brizard and T. S. Hahm, “Foundations of nonlinear gyrokinetic theory,” *Rev. Mod. Phys.* **79**, 421 (2007). [doi:10.1103/RevModPhys.79.421](https://doi.org/10.1103/RevModPhys.79.421)
- <a id="ref-carybrizard2009"></a>J. R. Cary and A. J. Brizard, “Hamiltonian theory of guiding-center motion,” *Rev. Mod. Phys.* **81**, 693 (2009). [doi:10.1103/RevModPhys.81.693](https://doi.org/10.1103/RevModPhys.81.693)
- <a id="ref-northrop1963"></a>T. G. Northrop, *The Adiabatic Motion of Charged Particles*, Interscience, 1963.

**Original and research works**

- <a id="ref-friemanchen"></a>E. A. Frieman and L. Chen, “Nonlinear gyrokinetic equations for low-frequency electromagnetic waves in general plasma equilibria,” *Phys. Fluids* **25**, 502 (1982). [doi:10.1063/1.863762](https://doi.org/10.1063/1.863762)
- <a id="ref-hazeltine1973"></a>R. D. Hazeltine, “Recursive derivation of the drift-kinetic equation,” *Plasma Phys.* **15**, 77 (1973). [doi:10.1088/0032-1028/15/1/009](https://doi.org/10.1088/0032-1028/15/1/009)
- <a id="ref-kruskal1962"></a>M. Kruskal, “Asymptotic theory of Hamiltonian and other systems with all solutions nearly periodic,” *J. Math. Phys.* **3**, 806 (1962). [doi:10.1063/1.1724285](https://doi.org/10.1063/1.1724285)
- <a id="ref-littlejohn1979"></a>R. G. Littlejohn, “A guiding center Hamiltonian: a new approach,” *J. Math. Phys.* **20**, 2445 (1979). [doi:10.1063/1.524053](https://doi.org/10.1063/1.524053)
- <a id="ref-littlejohn1983"></a>R. G. Littlejohn, “Variational principles of guiding centre motion,” *J. Plasma Phys.* **29**, 111 (1983). [doi:10.1017/S002237780000060X](https://doi.org/10.1017/S002237780000060X)
- <a id="ref-pastukhov"></a>V. P. Pastukhov, “Collisional losses of electrons from an adiabatic trap in a plasma with a positive potential,” *Nucl. Fusion* **14**, 3 (1974). [doi:10.1088/0029-5515/14/1/001](https://doi.org/10.1088/0029-5515/14/1/001)

### VI. Magnetohydrodynamics

**Syntheses and textbooks**

- <a id="ref-biskamp2000"></a>D. Biskamp, *Magnetic Reconnection in Plasmas*, Cambridge University Press, 2000. [doi:10.1017/CBO9780511599958](https://doi.org/10.1017/CBO9780511599958)
- <a id="ref-biskamp2003"></a>D. Biskamp, *Magnetohydrodynamic Turbulence*, Cambridge University Press, 2003. [doi:10.1017/CBO9780511535222](https://doi.org/10.1017/CBO9780511535222)
- <a id="ref-outer"></a>R. Fitzpatrick, [Asymptotic Matching](https://farside.ph.utexas.edu/teaching/plasma/lectures/node126.html), lecture notes on the outer tearing solution.
- <a id="ref-freidberg2014"></a>J. P. Freidberg, *Ideal MHD*, Cambridge, 2014.
- <a id="ref-goedbloedkeppenspoedts2019"></a>J. P. Goedbloed, R. Keppens, and S. Poedts, *Magnetohydrodynamics of Laboratory and Astrophysical Plasmas*, Cambridge, 2019.
- <a id="ref-hunana"></a>P. Hunana et al., [An introductory guide to fluid models with anisotropic temperatures. Part 1. CGL description and collisionless fluid hierarchy](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0022377819000801#page=40), *Journal of Plasma Physics* **85**, 205850602 (2019), equation (3.93).
- <a id="ref-jardin"></a>S. Jardin, *Computational Methods in Plasma Physics*, CRC Press, 2010.
- <a id="ref-priestforbes"></a>E. Priest and T. Forbes, *Magnetic Reconnection: MHD Theory and Applications*, Cambridge University Press, 2000.
- <a id="ref-shafranov1966"></a>V. D. Shafranov, “Plasma equilibrium in a magnetic field,” in *Reviews of Plasma Physics*, Vol. 2, ed. M. A. Leontovich, Consultants Bureau, 1966, pp. 103–151.
- <a id="ref-taylorreview"></a>J. B. Taylor, [Relaxation and magnetic reconnection in plasmas](https://courses.physics.ucsd.edu/2020/Winter/physics218b/JBTReview.pdf), *Reviews of Modern Physics* **58**, 741 (1986).
- <a id="ref-helicity"></a>University of Wisconsin–Madison, [Magnetic Helicity, Relaxation, and Self-Organization](https://magnetohydrodynamics.physics.wisc.edu/lecture29.html), *Classic Problems in MHD*.

**Original and research works**

- <a id="ref-bennett1934"></a>W. H. Bennett, “Magnetically self-focussing streams,” *Phys. Rev.* **45**, 890 (1934). [doi:10.1103/PhysRev.45.890](https://doi.org/10.1103/PhysRev.45.890)
- <a id="ref-bergerfield1984"></a>M. A. Berger and G. B. Field, “The topological properties of magnetic helicity,” *J. Fluid Mech.* **147**, 133 (1984). [doi:10.1017/S0022112084002019](https://doi.org/10.1017/S0022112084002019)
- <a id="ref-bernsteinfriemankruskalkulsrud1958"></a>I. B. Bernstein, E. A. Frieman, M. D. Kruskal, and R. M. Kulsrud, “An energy principle for hydromagnetic stability problems,” *Proc. R. Soc. Lond. A* **244**, 17 (1958).
- <a id="ref-chewgoldbergerlow1956"></a>G. F. Chew, M. L. Goldberger, and F. E. Low, “The Boltzmann equation and the one-fluid hydromagnetic equations in the absence of particle collisions,” *Proc. R. Soc. Lond. A* **236**, 112 (1956). [doi:10.1098/rspa.1956.0116](https://doi.org/10.1098/rspa.1956.0116)
- <a id="ref-connorhastietaylor"></a>J. W. Connor, R. J. Hastie, and J. B. Taylor, “Shear, periodicity, and plasma ballooning modes,” *Phys. Rev. Lett.* **40**, 396 (1978). [doi:10.1103/PhysRevLett.40.396](https://doi.org/10.1103/PhysRevLett.40.396)
- <a id="ref-elsasser"></a>W. M. Elsasser, [The Hydromagnetic Equations](https://journals.aps.org/pr/abstract/10.1103/PhysRev.79.183), *Physical Review* **79**, 183 (1950).
- <a id="ref-finnantonsen1985"></a>J. M. Finn and T. M. Antonsen, “Magnetic helicity: what is it and what is it good for?,” *Comments Plasma Phys. Control. Fusion* **9**, 111 (1985).
- <a id="ref-furthkilleenrosenbluth1963"></a>H. P. Furth, J. Killeen, and M. N. Rosenbluth, “Finite-resistivity instabilities of a sheet pinch,” *Phys. Fluids* **6**, 459 (1963). [doi:10.1063/1.1706761](https://doi.org/10.1063/1.1706761)
- <a id="ref-gradrubin1958"></a>H. Grad and H. Rubin, “Hydromagnetic equilibria and force-free fields,” in *Proceedings of the Second United Nations Conference on the Peaceful Uses of Atomic Energy*, Vol. 31, p. 190, 1958.
- <a id="ref-harris"></a>E. G. Harris, “On a plasma sheath separating regions of oppositely directed magnetic field,” *Il Nuovo Cimento* **23**, 115 (1962). [doi:10.1007/BF02733547](https://doi.org/10.1007/BF02733547)
- <a id="ref-loureiroschekochihincowley2007"></a>N. F. Loureiro, A. A. Schekochihin, and S. C. Cowley, “Instability of current sheets and formation of plasmoid chains,” *Phys. Plasmas* **14**, 100703 (2007). [doi:10.1063/1.2783986](https://doi.org/10.1063/1.2783986)
- <a id="ref-lundquist1950"></a>S. Lundquist, “Magneto-hydrostatic fields,” *Ark. Fys.* **2**, 361 (1950).
- <a id="ref-mercier1960"></a>C. Mercier, “Un critère nécessaire de stabilité hydromagnétique pour un plasma en symétrie de révolution,” *Nucl. Fusion* **1**, 47 (1960).
- <a id="ref-parker1957"></a>E. N. Parker, “Sweet's mechanism for merging magnetic fields in conducting fluids,” *J. Geophys. Res.* **62**, 509 (1957). [doi:10.1029/JZ062i004p00509](https://doi.org/10.1029/JZ062i004p00509)
- <a id="ref-petschek1964"></a>H. E. Petschek, “Magnetic field annihilation,” in *AAS–NASA Symposium on the Physics of Solar Flares*, NASA SP-50, p. 425, 1964.
- <a id="ref-rutherford"></a>P. H. Rutherford, “Nonlinear growth of the tearing mode,” *Phys. Fluids* **16**, 1903 (1973). [doi:10.1063/1.1694232](https://doi.org/10.1063/1.1694232)
- <a id="ref-shafranov1958"></a>V. D. Shafranov, “On magnetohydrodynamical equilibrium configurations,” *Sov. Phys. JETP* **6**, 545 (1958).
- <a id="ref-shafranov1956"></a>V. D. Shafranov, “The stability of a cylindrical gaseous conductor in a magnetic field,” *Sov. J. At. Energy* **1**, 709 (1956). [doi:10.1007/BF01480907](https://doi.org/10.1007/BF01480907)
- <a id="ref-solovev1968"></a>L. S. Solov'ev, “The theory of hydromagnetic stability of toroidal plasma configurations,” *Sov. Phys. JETP* **26**, 400 (1968).
- <a id="ref-strauss"></a>H. R. Strauss, “Nonlinear, three-dimensional magnetohydrodynamics of noncircular tokamaks,” *Phys. Fluids* **19**, 134 (1976). [doi:10.1063/1.861310](https://doi.org/10.1063/1.861310)
- <a id="ref-suydam1958"></a>B. R. Suydam, “Stability of a linear pinch,” in *Proceedings of the Second United Nations Conference on the Peaceful Uses of Atomic Energy*, Vol. 31, p. 157, 1958.
- <a id="ref-sweet1958"></a>P. A. Sweet, “The neutral point theory of solar flares,” in *Electromagnetic Phenomena in Cosmical Physics*, IAU Symposium 6, ed. B. Lehnert, Cambridge, 1958, p. 123.
- <a id="ref-taylor1974"></a>J. B. Taylor, “Relaxation of toroidal plasma and generation of reverse magnetic fields,” *Phys. Rev. Lett.* **33**, 1139 (1974). [doi:10.1103/PhysRevLett.33.1139](https://doi.org/10.1103/PhysRevLett.33.1139)
- <a id="ref-tummel"></a>K. Tummel et al., [Kinetic simulations of sheared flow stabilization in high-temperature Z-pinch plasmas](https://pubs.aip.org/aip/pop/article/26/6/062506/1061747/Kinetic-simulations-of-sheared-flow-stabilization), *Physics of Plasmas* **26**, 062506 (2019).
- <a id="ref-woltjer1958"></a>L. Woltjer, “A theorem on force-free magnetic fields,” *Proc. Natl. Acad. Sci. USA* **44**, 489 (1958). [doi:10.1073/pnas.44.6.489](https://doi.org/10.1073/pnas.44.6.489)

### VII. Magnetic confinement

**Syntheses and textbooks**

- <a id="ref-boozer2004"></a>A. H. Boozer, “Physics of magnetically confined plasmas,” *Rev. Mod. Phys.* **76**, 1071 (2004). [doi:10.1103/RevModPhys.76.1071](https://doi.org/10.1103/RevModPhys.76.1071)
- <a id="ref-dhaeseleer1991"></a>W. D. D'haeseleer, W. N. G. Hitchon, J. D. Callen, and J. L. Shohet, *Flux Coordinates and Magnetic Field Structure*, Springer, 1991.
- <a id="ref-neo"></a>R. Fitzpatrick, [Neoclassical Transport](https://farside.ph.utexas.edu/teaching/plasma1/Fusionhtml/node41.html), lecture notes.
- <a id="ref-helandersigmar2002"></a>P. Helander and D. J. Sigmar, *Collisional Transport in Magnetized Plasmas*, Cambridge, 2002.
- <a id="ref-helander2014"></a>P. Helander, “Theory of plasma confinement in non-axisymmetric magnetic fields,” *Rep. Prog. Phys.* **77**, 087001 (2014). [doi:10.1088/0034-4885/77/8/087001](https://doi.org/10.1088/0034-4885/77/8/087001); corrigendum **81**, 099501 (2018). [doi:10.1088/1361-6633/aac9f0](https://doi.org/10.1088/1361-6633/aac9f0)
- <a id="ref-hintonhazeltine1976"></a>F. L. Hinton and R. D. Hazeltine, “Theory of plasma transport in toroidal confinement systems,” *Rev. Mod. Phys.* **48**, 239 (1976). [doi:10.1103/RevModPhys.48.239](https://doi.org/10.1103/RevModPhys.48.239)
- <a id="ref-hirshman"></a>S. P. Hirshman and D. J. Sigmar, “Neoclassical transport of impurities in tokamak plasmas,” *Nucl. Fusion* **21**, 1079 (1981). [doi:10.1088/0029-5515/21/9/003](https://doi.org/10.1088/0029-5515/21/9/003)
- <a id="ref-kikuchi"></a>M. Kikuchi, K. Lackner, and M. Q. Tran (eds.), *Fusion Physics*, International Atomic Energy Agency, 2012.
- <a id="ref-wesson"></a>J. Wesson, *Tokamaks*, 4th ed., Oxford University Press, 2011.
- <a id="ref-white"></a>R. B. White, *The Theory of Toroidally Confined Plasmas*, 3rd ed., Imperial College Press, 2014.

**Original and research works**

- <a id="ref-bickertonconnortaylor1971"></a>R. J. Bickerton, J. W. Connor, and J. B. Taylor, “Diffusion driven plasma currents and bootstrap tokamak,” *Nature Phys. Sci.* **229**, 110 (1971). [doi:10.1038/physci229110a0](https://doi.org/10.1038/physci229110a0)
- <a id="ref-boozer1981"></a>A. H. Boozer, “Plasma equilibrium with rational magnetic surfaces,” *Phys. Fluids* **24**, 1999 (1981). [doi:10.1063/1.863297](https://doi.org/10.1063/1.863297)
- <a id="ref-boozer1983"></a>A. H. Boozer, “Transport and isomorphic equilibria,” *Phys. Fluids* **26**, 496 (1983). [doi:10.1063/1.864166](https://doi.org/10.1063/1.864166)
- <a id="ref-caryshasharina1997"></a>J. R. Cary and S. G. Shasharina, “Helical plasma confinement devices with good confinement properties,” *Phys. Rev. Lett.* **78**, 674 (1997). [doi:10.1103/PhysRevLett.78.674](https://doi.org/10.1103/PhysRevLett.78.674)
- <a id="ref-caryshasharinapop"></a>J. R. Cary and S. G. Shasharina, “Omnigenity and quasihelicity in helical plasma confinement systems,” *Phys. Plasmas* **4**, 3323 (1997). [doi:10.1063/1.872473](https://doi.org/10.1063/1.872473)
- <a id="ref-chirikov"></a>B. V. Chirikov, “A universal instability of many-dimensional oscillator systems,” *Phys. Rep.* **52**, 263 (1979). [doi:10.1016/0370-1573(79)90023-1](https://doi.org/10.1016/0370-1573%2879%2990023-1)
- <a id="ref-galeevsagdeev1968"></a>A. A. Galeev and R. Z. Sagdeev, “Transport phenomena in a collisionless plasma in a toroidal magnetic system,” *Sov. Phys. JETP* **26**, 233 (1968).
- <a id="ref-garrenboozer"></a>D. A. Garren and A. H. Boozer, “Existence of quasihelically symmetric stellarators,” *Phys. Fluids B* **3**, 2822 (1991). [doi:10.1063/1.859916](https://doi.org/10.1063/1.859916)
- <a id="ref-hamada1962"></a>S. Hamada, “Hydromagnetic equilibria and their proper coordinates,” *Nucl. Fusion* **2**, 23 (1962). [doi:10.1088/0029-5515/2/1-2/005](https://doi.org/10.1088/0029-5515/2/1-2/005)
- <a id="ref-helanderion"></a>P. Helander, [On ion flow caused by the inductive electric field in a tokamak](https://scientific-publications.ukaea.uk/wp-content/uploads/Published/POPVOL8p4700.pdf#page=3), *Physics of Plasmas* **8**, 4700 (2001).
- <a id="ref-kruskalkulsrud1958"></a>M. D. Kruskal and R. M. Kulsrud, “Equilibrium of a magnetically confined plasma in a toroid,” *Phys. Fluids* **1**, 265 (1958). [doi:10.1063/1.1705884](https://doi.org/10.1063/1.1705884)
- <a id="ref-landremancatto2012"></a>M. Landreman and P. J. Catto, “Omnigenity as generalized quasisymmetry,” *Phys. Plasmas* **19**, 056103 (2012). [doi:10.1063/1.3693187](https://doi.org/10.1063/1.3693187)
- <a id="ref-landremansengupta"></a>M. Landreman and W. Sengupta, “Direct construction of optimized stellarator shapes. Part 1. Theory in cylindrical coordinates,” *J. Plasma Phys.* **84**, 905840616 (2018). [doi:10.1017/S0022377818001289](https://doi.org/10.1017/S0022377818001289)
- <a id="ref-newcomb"></a>W. A. Newcomb, [Magnetic Differential Equations](https://pubs.aip.org/aip/pfl/article-abstract/2/4/362/823577/Magnetic-Differential-Equations), *Physics of Fluids* **2**, 362 (1959).
- <a id="ref-nuhrenberg"></a>J. Nührenberg and R. Zille, “Quasi-helically symmetric toroidal stellarators,” *Phys. Lett. A* **129**, 113 (1988). [doi:10.1016/0375-9601(88)90080-1](https://doi.org/10.1016/0375-9601%2888%2990080-1)
- <a id="ref-pfirschschlueter1962"></a>D. Pfirsch and A. Schlüter, “Der Einfluß der elektrischen Leitfähigkeit auf das Gleichgewichtsverhalten von Plasmen niedrigen Drucks in Stellaratoren,” Max-Planck-Institut report MPI/PA/7/62, 1962.
- <a id="ref-rechester"></a>A. B. Rechester and M. N. Rosenbluth, “Electron heat transport in a tokamak with destroyed magnetic surfaces,” *Phys. Rev. Lett.* **40**, 38 (1978). [doi:10.1103/PhysRevLett.40.38](https://doi.org/10.1103/PhysRevLett.40.38)
- <a id="ref-measures"></a>E. Rodríguez, E. J. Paul and A. Bhattacharjee, [Measures of quasisymmetry for stellarators](https://arxiv.org/abs/2109.13080), *J. Plasma Phys.* **88**, 905880109 (2022). [doi:10.1017/S0022377821001331](https://doi.org/10.1017/S0022377821001331)
- <a id="ref-rodriguezhelanderbhattacharjee2020"></a>E. Rodríguez, P. Helander, and A. Bhattacharjee, “Necessary and sufficient conditions for quasisymmetry,” *Phys. Plasmas* **27**, 062501 (2020). [doi:10.1063/5.0008551](https://doi.org/10.1063/5.0008551)
- <a id="ref-ware"></a>A. A. Ware, [Pinch Effect for Trapped Particles in a Tokamak](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.25.15), *Physical Review Letters* **25**, 15 (1970).

### VIII. Drift waves and turbulence

**Syntheses and textbooks**

- <a id="ref-balescu2005"></a>R. Balescu, *Aspects of Anomalous Transport in Plasmas*, Institute of Physics Publishing, 2005.
- <a id="ref-diamond"></a>P. H. Diamond, S.-I. Itoh and K. Itoh, [Modern Plasma Physics, volume 1, Physical Kinetics of Turbulent Plasmas](https://assets.cambridge.org/97805218/69201/toc/9780521869201_toc.pdf), Cambridge University Press (2010).
- <a id="ref-zonalreview"></a>P. H. Diamond, S.-I. Itoh, K. Itoh, and T. S. Hahm, “Zonal flows in plasma—a review,” *Plasma Phys. Control. Fusion* **47**, R35 (2005). [doi:10.1088/0741-3335/47/5/R01](https://doi.org/10.1088/0741-3335/47/5/R01)
- <a id="ref-horton"></a>W. Horton, [Drift waves and transport](https://journals.aps.org/rmp/abstract/10.1103/RevModPhys.71.735), *Reviews of Modern Physics* **71**, 735 (1999). [doi:10.1103/RevModPhys.71.735](https://doi.org/10.1103/RevModPhys.71.735)
- <a id="ref-horton2018"></a>W. Horton, *Turbulent Transport in Magnetized Plasmas*, 2nd ed., World Scientific, 2018.
- <a id="ref-krommes2012"></a>J. A. Krommes, “The gyrokinetic description of microturbulence in magnetized plasmas,” *Annu. Rev. Fluid Mech.* **44**, 175 (2012). [doi:10.1146/annurev-fluid-120710-101223](https://doi.org/10.1146/annurev-fluid-120710-101223)
- <a id="ref-scott"></a>B. D. Scott, *Turbulence and Instabilities in Magnetised Plasmas*, Vol. 1, *Fluid Drift Turbulence*, and Vol. 2, *Gyrokinetic Theory and Gyrofluid Turbulence*, IOP Publishing, 2021. [doi:10.1088/978-0-7503-2504-2](https://doi.org/10.1088/978-0-7503-2504-2) (Vol. 1), [doi:10.1088/978-0-7503-3855-4](https://doi.org/10.1088/978-0-7503-3855-4) (Vol. 2)

**Original and research works**

- <a id="ref-biglari"></a>H. Biglari, P. H. Diamond, and P. W. Terry, “Influence of sheared poloidal rotation on edge turbulence,” *Phys. Fluids B* **2**, 1 (1990). [doi:10.1063/1.859529](https://doi.org/10.1063/1.859529)
- <a id="ref-drummondpines1962"></a>W. E. Drummond and D. Pines, “Nonlinear stability of plasma oscillations,” *Nucl. Fusion Suppl.*, Part 3, 1049 (1962).
- <a id="ref-hm"></a>A. Hasegawa and K. Mima, “Pseudo-three-dimensional turbulence in magnetized nonuniform plasma,” *Physics of Fluids* **21**, 87 (1978). [doi:10.1063/1.862083](https://doi.org/10.1063/1.862083)
- <a id="ref-plunk"></a>G. G. Plunk, S. C. Cowley, A. A. Schekochihin and T. Tatsuno, [Two-dimensional gyrokinetic turbulence](https://arxiv.org/abs/0904.0243), *J. Fluid Mech.* **664**, 407 (2010). [doi:10.1017/S002211201000371X](https://doi.org/10.1017/S002211201000371X)
- <a id="ref-vedenovvelikhovsagdeev1962"></a>A. A. Vedenov, E. P. Velikhov, and R. Z. Sagdeev, “Quasilinear theory of plasma oscillations,” *Nucl. Fusion Suppl.*, Part 2, 465 (1962).
- <a id="ref-hw"></a>M. Wakatani and A. Hasegawa, “A collisional drift wave description of plasma edge turbulence,” *Physics of Fluids* **27**, 611 (1984). [doi:10.1063/1.864660](https://doi.org/10.1063/1.864660)

### IX. Fusion energy and exhaust

**Syntheses and textbooks**

- <a id="ref-atzeni"></a>S. Atzeni and J. Meyer-ter-Vehn, [The Physics of Inertial Fusion](https://academic.oup.com/book/27812), Oxford University Press (2004).
- <a id="ref-bornatici"></a>M. Bornatici, R. Cano, O. De Barbieri, and F. Engelmann, “Electron cyclotron emission and absorption in fusion plasmas,” *Nucl. Fusion* **23**, 1153 (1983). [doi:10.1088/0029-5515/23/9/005](https://doi.org/10.1088/0029-5515/23/9/005)
- <a id="ref-fisch"></a>N. J. Fisch, [Theory of current drive in plasmas](https://journals.aps.org/rmp/abstract/10.1103/RevModPhys.59.175), *Reviews of Modern Physics* **59**, 175 (1987).
- <a id="ref-franklin2003"></a>R. N. Franklin, “The plasma–sheath boundary region,” *J. Phys. D: Appl. Phys.* **36**, R309 (2003). [doi:10.1088/0022-3727/36/22/R01](https://doi.org/10.1088/0022-3727/36/22/R01)
- <a id="ref-fusion"></a>J. P. Freidberg, [Plasma Physics and Fusion Energy](https://www.cambridge.org/core/books/abs/plasma-physics-and-fusion-energy/overview-of-magnetic-fusion/13C4B00BE80E9477BB60F7400397A437), Cambridge University Press (2007).
- <a id="ref-fundamenski"></a>W. Fundamenski, “Parallel heat flux limits in the tokamak scrape-off layer,” *Plasma Phys. Control. Fusion* **47**, R163 (2005). [doi:10.1088/0741-3335/47/11/R01](https://doi.org/10.1088/0741-3335/47/11/R01)
- <a id="ref-greenwald"></a>M. Greenwald, “Density limits in toroidal plasmas,” *Plasma Phys. Control. Fusion* **44**, R27 (2002). [doi:10.1088/0741-3335/44/8/201](https://doi.org/10.1088/0741-3335/44/8/201)
- <a id="ref-mit"></a>Z. S. Hartwig and Y. A. Podpaly, [Magnetic fusion energy formulary](https://library.psfc.mit.edu/catalog/online_pubs/MFE_formulary_2014.pdf#page=100), February 2014 revision, two-point model for diverted scrape-off layers.
- <a id="ref-hutchinson"></a>I. H. Hutchinson, *Principles of Plasma Diagnostics*, 2nd ed., Cambridge University Press, 2002. [doi:10.1017/CBO9780511613630](https://doi.org/10.1017/CBO9780511613630)
- <a id="ref-riemann1991"></a>K.-U. Riemann, “The Bohm criterion and sheath formation,” *J. Phys. D* **24**, 493 (1991). [doi:10.1088/0022-3727/24/4/001](https://doi.org/10.1088/0022-3727/24/4/001)
- <a id="ref-robertson2013"></a>S. Robertson, “Sheaths in laboratory and space plasmas,” *Plasma Phys. Control. Fusion* **55**, 093001 (2013). [doi:10.1088/0741-3335/55/9/093001](https://doi.org/10.1088/0741-3335/55/9/093001)
- <a id="ref-stangeby"></a>P. C. Stangeby, *The Plasma Boundary of Magnetic Fusion Devices*, Institute of Physics Publishing, 2000.
- <a id="ref-wurzel"></a>S. E. Wurzel and S. C. Hsu, [Progress toward fusion energy breakeven and gain as measured against the Lawson criterion](https://arxiv.org/abs/2105.10954), *Physics of Plasmas* **29**, 062103 (2022).

**Original and research works**

- <a id="ref-bohm1949"></a>D. Bohm, in *The Characteristics of Electrical Discharges in Magnetic Fields*, ed. A. Guthrie and R. K. Wakerling, McGraw-Hill, 1949, Ch. 3.
- <a id="ref-bosch"></a>H.-S. Bosch and G. M. Hale, [Improved formulas for fusion cross-sections and thermal reactivities](https://inis.iaea.org/records/4crxt-2ed10), *Nuclear Fusion* **32**, 611 (1992).
- <a id="ref-child1911"></a>C. D. Child, “Discharge from hot CaO,” *Phys. Rev.* (Series I) **32**, 492 (1911). [doi:10.1103/PhysRevSeriesI.32.492](https://doi.org/10.1103/PhysRevSeriesI.32.492)
- <a id="ref-gaffey"></a>J. D. Gaffey, “Energetic ion distribution resulting from neutral beam injection in tokamaks,” *J. Plasma Phys.* **16**, 149 (1976). [doi:10.1017/S0022377800020134](https://doi.org/10.1017/S0022377800020134)
- <a id="ref-langmuir1913"></a>I. Langmuir, “The effect of space charge and residual gases on thermionic currents in high vacuum,” *Phys. Rev.* **2**, 450 (1913). [doi:10.1103/PhysRev.2.450](https://doi.org/10.1103/PhysRev.2.450)
- <a id="ref-lawson"></a>J. D. Lawson, [Some criteria for a power producing thermonuclear reactor](https://doi.org/10.1088/0370-1301/70/1/303), *Proceedings of the Physical Society B* **70**, 6 (1957).
- <a id="ref-nuckolls"></a>J. Nuckolls, L. Wood, A. Thiessen and G. Zimmerman, [Laser Compression of Matter to Super-High Densities: Thermonuclear (CTR) Applications](https://www.nature.com/articles/239139a0), *Nature* **239**, 139–142 (1972).
- <a id="ref-troyon"></a>F. Troyon et al., “MHD-limits to plasma confinement,” *Plasma Phys. Control. Fusion* **26**, 209 (1984). [doi:10.1088/0741-3335/26/1A/319](https://doi.org/10.1088/0741-3335/26/1A/319)
- <a id="ref-wilkie"></a>G. Wilkie, I. Abel, E. Highcock and W. Dorland, [Validating modelling assumptions of alpha particles in electrostatic turbulence](https://arxiv.org/pdf/1408.4967#page=6), *J. Plasma Phys.* **81**, 905810306 (2015). [doi:10.1017/S002237781400124X](https://doi.org/10.1017/S002237781400124X)

### Lean formalizations

These libraries formalize plasma physics or neighboring subjects in Lean 4. The
descriptions follow the papers and the source as of 15 December 2026, and as of
22 December 2026 for PlasmaLean and 1 January 2027 for Miller's. The code was not built here.

- <a id="ref-bedrossian"></a>J. Bedrossian, “Formalization of Landau damping in the Vlasov–Poisson equations in Lean,” [arXiv:2609.16801](https://arxiv.org/abs/2609.16801) (2026). Code: [LandauDamping-Public](https://github.com/Jacob24876/LandauDamping-Public) and the general analysis library [AnalysisBase-Public](https://github.com/Jacob24876/AnalysisBase-Public), Apache 2.0. The theorem of Mouhot and Villani on nonlinear Landau damping on the torus in any dimension, for small backgrounds and Gevrey index between one third and one, with global existence, uniqueness and scattering to free transport.
- <a id="ref-bekheet"></a>A. Bekheet, [Lean 4 Physics Proof Library](https://bekheet.ca/projects/formal-em-fluids.html) (2026), web page. Code: [lean-mwe](https://github.com/a-bekheet/lean-mwe), Apache 2.0. Electromagnetic waves in vacuum, dielectrics and conductors, ideal and resistive MHD, Grad–Shafranov and field-reversed equilibria, and the vorticity and pressure equations of incompressible Navier–Stokes flow.
- <a id="ref-gadgil"></a>S. Gadgil, [PlasmaLean](https://github.com/siddhartha-gadgil/PlasmaLean) (2026), Apache 2.0, with the working paper “Magnetic tori, trapped particles and pressure near a circular magnetic axis” in its directory `paper`. A library for the AI-assisted design of a stellarator, organized as a kernel of basic models, sanity checks for the kernel, and verified results. It treats vacuum magnetic fields with nested invariant tori and rotational transform, field lines and their return maps, magnetic mirrors and bounce actions, and guiding-centre orbits that stay in a certified flux tube over a finite time. Many of its certificates are generated Lean modules in libraries that are built on demand.
- <a id="ref-ilin"></a>V. Ilin, “Semi-Autonomous Formalization of the Vlasov-Maxwell-Landau Equilibrium,” [arXiv:2603.15929](https://arxiv.org/abs/2603.15929) (2026). Code: [Autoformalization, directory `landau`](https://github.com/Vilin97/Autoformalization/tree/main/landau). Smooth positive steady states of the one-species Vlasov–Maxwell–Landau system with Coulomb collisions on a three-torus are uniform Maxwellians, with zero electric and constant magnetic field.
- <a id="ref-miller"></a>J. K. Miller, “A Formalization of the Mean-Field Derivation of the Vlasov Equation,” [arXiv:2607.08986](https://arxiv.org/abs/2607.08986) (2026). Code: [Vlasov_Meanfield_Formalization](https://github.com/Hydrodynamical/Vlasov_Meanfield_Formalization), Apache 2.0, read at commit `16d4353`, with a maintained version in [LeanPool](https://github.com/LeanPool/lean-pool/tree/main/LeanPool/Vlasov). For the Vlasov equation on Euclidean space with a Lipschitz gradient force and data with a finite first moment: well-posedness forward in time, Dobrushin's stability estimate in the Wasserstein distance $W_1$, the mean-field limit of the particle system, and, on a short time interval and under further regularity, that weak solutions are transported by the flow.
