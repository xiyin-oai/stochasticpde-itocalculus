/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Probability Theory Infrastructure

Foundational probability theory definitions and lemmas for the Itô formula proof,
combining content from:
- `Probability/Basic.lean` — IsGaussian, independence, conditional expectation, set integrals
- `Probability/Pythagoras.lean` — L² Pythagorean theorem
- `Probability/IndependenceHelpers.lean` — σ-algebra ↔ RV independence bridge
- `SetIntegralHelpers.lean` — set integral lemmas for adapted × independent products

## Main Definitions

* `IndepRV` — independence of random variables (wrapper for `IndepFun`)
* `IndependentIncrements` — independent increments property
* `IsGaussian` — Gaussian distribution via characteristic function

## Main Results

* `setIntegral_of_indep_eq_measure_mul_integral` — ∫_A X dμ = μ(A) * E[X] for independent X
* `sum_sq_integral_eq_sum_integral_sq` — L² Pythagorean theorem
* `integral_mul_zero_of_indep_zero_mean` — E[X·Y] = 0 for independent X, zero-mean Y
* `setIntegral_mul_zero_of_adapted_and_indep_zero_mean` — ∫_A g·h dμ = 0
* `gaussian_affine` — Gaussian preserved under affine transformation

## References

* Durrett, "Probability: Theory and Examples"
* Williams, "Probability with Martingales"
* Karatzas, Shreve, "Brownian Motion and Stochastic Calculus"
-/

namespace SPDE.Probability

open MeasureTheory MeasurableSpace
open scoped MeasureTheory ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## Conditional Expectation Properties -/

section ConditionalExpectation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Conditional expectation is AE-strongly measurable -/
theorem condexp_ae_measurable (G : MeasurableSpace Ω) (_hG : G ≤ ‹MeasurableSpace Ω›)
    (f : Ω → E) (_hf : Integrable f μ) :
    AEStronglyMeasurable (μ[f|G]) μ :=
  (stronglyMeasurable_condExp (m := G)).aestronglyMeasurable

/-- Linearity of conditional expectation (addition) -/
theorem condexp_add' (G : MeasurableSpace Ω) (_hG : G ≤ ‹MeasurableSpace Ω›)
    (f g : Ω → E) (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[f + g|G] =ᵐ[μ] μ[f|G] + μ[g|G] :=
  condExp_add hf hg G

/-- Linearity of conditional expectation (scalar multiplication) -/
theorem condexp_smul' (G : MeasurableSpace Ω) (_hG : G ≤ ‹MeasurableSpace Ω›)
    (c : ℝ) (f : Ω → E) :
    μ[c • f|G] =ᵐ[μ] c • μ[f|G] :=
  condExp_smul c f G

end ConditionalExpectation

/-! ## Independence -/

section Independence

variable {E : Type*} [MeasurableSpace E]

/-- Two random variables are independent if their σ-algebras are independent -/
def IndepRV (X : Ω → E) (Y : Ω → E) (μ : Measure Ω) : Prop :=
  ProbabilityTheory.IndepFun X Y μ

/-- Independent increments: for disjoint intervals, the increments are independent -/
def IndependentIncrements {ι : Type*} [Preorder ι]
    (X : ι → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ s t u v : ι, s ≤ t → t ≤ u → u ≤ v →
    IndepRV (fun ω => X t ω - X s ω) (fun ω => X v ω - X u ω) μ

end Independence

/-! ## Independence and Integral Factorization

The main result: for a random variable X that is m₁-measurable and independent
of m₂, and for any A ∈ m₂, we have ∫_A X dμ = μ(A) * ∫ X dμ.
-/

section IndepIntegral

open ProbabilityTheory

/-- Key lemma: For a random variable X independent of σ-algebra G, and A ∈ G,
    the integral over A equals μ(A) * E[X]. -/
theorem setIntegral_of_indep_eq_measure_mul_integral
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    {μ : @Measure Ω m₀} [IsProbabilityMeasure μ] [SigmaFinite (μ.trim hm₂)]
    {f : Ω → ℝ}
    (hf_meas : StronglyMeasurable[m₁] f)
    (hf_int : Integrable f μ)
    (hindep : Indep m₁ m₂ μ)
    (A : Set Ω) (hA : @MeasurableSet Ω m₂ A) :
    ∫ ω in A, f ω ∂μ = (μ A).toReal * ∫ ω, f ω ∂μ := by
  have hcondexp : μ[f|m₂] =ᵐ[μ] fun _ => ∫ ω, f ω ∂μ := condExp_indep_eq hm₁ hm₂ hf_meas hindep
  have hdefining : ∫ ω in A, f ω ∂μ = ∫ ω in A, μ[f|m₂] ω ∂μ := (setIntegral_condExp hm₂ hf_int hA).symm
  have hae_int : ∫ ω in A, μ[f|m₂] ω ∂μ = ∫ ω in A, (∫ ω', f ω' ∂μ) ∂μ := by
    apply setIntegral_congr_ae (hm₂ A hA)
    filter_upwards [hcondexp] with ω hω _
    exact hω
  have hconst : ∫ ω in A, (∫ ω', f ω' ∂μ) ∂μ = (∫ ω', f ω' ∂μ) * (μ A).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
  calc ∫ ω in A, f ω ∂μ
      = ∫ ω in A, μ[f|m₂] ω ∂μ := hdefining
    _ = ∫ ω in A, (∫ ω', f ω' ∂μ) ∂μ := hae_int
    _ = (∫ ω', f ω' ∂μ) * (μ A).toReal := hconst
    _ = (μ A).toReal * ∫ ω', f ω' ∂μ := mul_comm _ _

/-- If X has zero mean and is independent of G, then ∫_A X dμ = 0 for all A ∈ G. -/
theorem setIntegral_eq_zero_of_indep_zero_mean
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    {μ : @Measure Ω m₀} [IsProbabilityMeasure μ] [SigmaFinite (μ.trim hm₂)]
    {f : Ω → ℝ}
    (hf_meas : StronglyMeasurable[m₁] f)
    (hf_int : Integrable f μ)
    (hindep : Indep m₁ m₂ μ)
    (hmean : ∫ ω, f ω ∂μ = 0)
    (A : Set Ω) (hA : @MeasurableSet Ω m₂ A) :
    ∫ ω in A, f ω ∂μ = 0 := by
  rw [setIntegral_of_indep_eq_measure_mul_integral hm₁ hm₂ hf_meas hf_int hindep A hA, hmean, mul_zero]

/-- A function f is strongly measurable w.r.t. comap f inferInstance. -/
theorem stronglyMeasurable_comap_self {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℝ) :
    StronglyMeasurable[MeasurableSpace.comap f inferInstance] f := by
  have hmeas : @Measurable Ω ℝ (MeasurableSpace.comap f inferInstance) _ f := by
    intro s hs
    exact ⟨s, hs, rfl⟩
  exact hmeas.stronglyMeasurable

/-- The comap σ-algebra is ≤ the ambient σ-algebra when f is measurable. -/
theorem comap_le_of_measurable' {Ω : Type*} {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : @Measurable Ω ℝ m _ f) :
    MeasurableSpace.comap f inferInstance ≤ m :=
  MeasurableSpace.comap_le_iff_le_map.mpr (fun _ hs => hf hs)

end IndepIntegral

/-! ## Gaussian Distribution -/

section Gaussian

open ProbabilityTheory

/-- A random variable X has Gaussian distribution N(m, v) if its characteristic function
    is E[exp(itX)] = exp(itm - vt²/2). -/
structure IsGaussian (X : Ω → ℝ) (μ : Measure Ω) (mean : ℝ) (variance : ℝ) : Prop where
  variance_nonneg : variance ≥ 0
  integrable : Integrable X μ
  mean_eq : ∫ ω, X ω ∂μ = mean
  variance_eq : ∫ ω, (X ω - mean)^2 ∂μ = variance
  char_function : ∀ t : ℝ, ∫ ω, Complex.exp (Complex.I * t * X ω) ∂μ =
    Complex.exp (Complex.I * t * mean - variance * t^2 / 2)

/-- From the characteristic function at t=0, a Gaussian RV lives on a probability space. -/
theorem IsGaussian.isProbabilityMeasure {X : Ω → ℝ} {μ : Measure Ω} {mean variance : ℝ}
    (h : IsGaussian X μ mean variance) : IsProbabilityMeasure μ := by
  have h0 : ∫ ω, (1 : ℂ) ∂μ = 1 := by
    have hcf := h.char_function 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] at hcf
    rw [show (0 : ℂ) - ↑variance * (0 : ℂ) ^ 2 / 2 = 0 from by ring,
        Complex.exp_zero] at hcf
    exact hcf
  have h_int : Integrable (fun _ : Ω => (1 : ℂ)) μ := by
    by_contra h_not; simp [integral_undef h_not] at h0
  have _hfin : IsFiniteMeasure μ := by
    constructor
    calc μ Set.univ = ∫⁻ _, 1 ∂μ := (lintegral_one).symm
      _ = ∫⁻ a, ‖(fun _ : Ω => (1 : ℂ)) a‖ₑ ∂μ := by congr 1; ext; simp
      _ < ⊤ := h_int.hasFiniteIntegral
  constructor
  suffices h_univ : (μ Set.univ).toReal = 1 by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), h_univ, ENNReal.ofReal_one]
  have h_real : ∫ ω, (1 : ℝ) ∂μ = 1 := by
    have key : (↑(∫ ω, (1 : ℝ) ∂μ) : ℂ) = 1 := by
      exact ((@integral_ofReal Ω _ μ ℂ _ (fun _ => (1 : ℝ))).symm).trans h0
    exact_mod_cast key
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h_real
  exact h_real

/-- The pushforward of μ by a Gaussian RV X is the Gaussian measure on ℝ. -/
theorem IsGaussian.map_eq_gaussianReal {X : Ω → ℝ} {μ : Measure Ω} {mean variance : ℝ}
    (h : IsGaussian X μ mean variance) :
    μ.map X = gaussianReal mean ⟨variance, h.variance_nonneg⟩ := by
  have := h.isProbabilityMeasure
  have hX_am : AEMeasurable X μ := h.integrable.aemeasurable
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map hX_am (by fun_prop), charFun_gaussianReal]
  have hcf := h.char_function t
  simp_rw [show ∀ ω, (t : ℂ) * ↑(X ω) * Complex.I = Complex.I * ↑t * ↑(X ω) from
    fun ω => by ring]
  rw [hcf]; congr 1
  simp only [NNReal.coe_mk]; ring

/-- All moments of a Gaussian random variable exist. -/
theorem IsGaussian.all_moments {X : Ω → ℝ} {μ : Measure Ω} {mean variance : ℝ}
    (h : IsGaussian X μ mean variance) :
    ∀ n : ℕ, Integrable (fun ω => (X ω)^n) μ := by
  intro n
  have _hprob := h.isProbabilityMeasure
  have hX_am : AEMeasurable X μ := h.integrable.aemeasurable
  have hmap := h.map_eq_gaussianReal
  open ProbabilityTheory in
  have hint_abs : Integrable (fun x : ℝ => |x| ^ n)
      (gaussianReal mean ⟨variance, h.variance_nonneg⟩) := by
    apply integrable_pow_abs_of_mem_interior_integrableExpSet _ n
    simp only [← Function.id_def, integrableExpSet_id_gaussianReal, interior_univ, Set.mem_univ]
  rw [← hmap] at hint_abs
  have hint_abs_X : Integrable (fun ω => |X ω| ^ n) μ :=
    hint_abs.comp_aemeasurable hX_am
  exact hint_abs_X.mono (h.integrable.aestronglyMeasurable.pow n)
    (by filter_upwards with ω; simp [norm_pow, Real.norm_eq_abs])

/-- Gaussian is preserved under affine transformation -/
theorem gaussian_affine {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {m v : ℝ}
    (hX : IsGaussian X μ m v) (a b : ℝ) :
    IsGaussian (fun ω => a * X ω + b) μ (a * m + b) (a^2 * v) where
  variance_nonneg := mul_nonneg (sq_nonneg a) hX.variance_nonneg
  integrable := (hX.integrable.const_mul a).add (integrable_const b)
  mean_eq := by
    rw [integral_add (hX.integrable.const_mul a) (integrable_const b)]
    rw [integral_const_mul, integral_const, smul_eq_mul]
    simp only [probReal_univ, one_mul, hX.mean_eq]
  variance_eq := by
    have h : (fun ω => (a * X ω + b - (a * m + b))^2) = (fun ω => a^2 * (X ω - m)^2) := by
      ext ω; ring
    rw [h, integral_const_mul, hX.variance_eq]
  char_function := fun t => by
    have heq : ∀ ω, Complex.exp (Complex.I * t * ↑(a * X ω + b)) =
               Complex.exp (Complex.I * t * b) * Complex.exp (Complex.I * (t * a) * X ω) := fun ω => by
      rw [← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      ring
    have hcast : ∀ ω : Ω, Complex.exp (Complex.I * (↑t * ↑a) * ↑(X ω)) =
                 Complex.exp (Complex.I * ↑(t * a) * ↑(X ω)) := fun _ => by
      simp only [Complex.ofReal_mul]
    have hint : ∫ ω, Complex.exp (Complex.I * t * ↑(a * X ω + b)) ∂μ =
                Complex.exp (Complex.I * t * b) * ∫ ω, Complex.exp (Complex.I * (t * a) * X ω) ∂μ := by
      have h1 : ∫ ω, Complex.exp (Complex.I * t * ↑(a * X ω + b)) ∂μ =
                ∫ ω, Complex.exp (Complex.I * t * b) * Complex.exp (Complex.I * (t * a) * X ω) ∂μ := by
        apply integral_congr_ae; filter_upwards with ω; exact heq ω
      rw [h1]
      exact integral_const_mul _ _
    rw [hint]
    have h2 : ∫ ω, Complex.exp (Complex.I * (↑t * ↑a) * ↑(X ω)) ∂μ =
              ∫ ω, Complex.exp (Complex.I * ↑(t * a) * ↑(X ω)) ∂μ := by
      apply integral_congr_ae; filter_upwards with ω; exact hcast ω
    rw [h2, hX.char_function (t * a)]
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    ring

end Gaussian

/-! ## L² Pythagorean Theorem -/

open Finset

/-- L² Pythagoras: if E[aᵢ·aⱼ] = 0 for i ≠ j, then E[(Σ aᵢ)²] = Σ E[aᵢ²]. -/
theorem sum_sq_integral_eq_sum_integral_sq {n : ℕ}
    (a : Fin n → Ω → ℝ)
    (h_cross_int : ∀ i j : Fin n, Integrable (fun ω => a i ω * a j ω) μ)
    (h_orthog : ∀ i j : Fin n, i ≠ j → ∫ ω, a i ω * a j ω ∂μ = 0) :
    ∫ ω, (∑ i : Fin n, a i ω) ^ 2 ∂μ =
    ∑ i : Fin n, ∫ ω, (a i ω) ^ 2 ∂μ := by
  have hexpand : ∀ ω, (∑ i : Fin n, a i ω) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, a i ω * a j ω := by
    intro ω; simp [sq, sum_mul_sum]
  simp_rw [hexpand]
  have h_inner_int : ∀ i : Fin n,
      Integrable (fun ω => ∑ j : Fin n, a i ω * a j ω) μ :=
    fun i => integrable_finset_sum _ (fun j _ => h_cross_int i j)
  rw [integral_finset_sum _ (fun i _ => h_inner_int i)]
  simp_rw [integral_finset_sum _ (fun j _ => h_cross_int _ j)]
  congr 1; ext i
  rw [← add_sum_erase _ _ (mem_univ i)]
  have hoff : ∑ j ∈ univ.erase i, ∫ ω, a i ω * a j ω ∂μ = 0 :=
    sum_eq_zero (fun j hj => h_orthog i j (ne_of_mem_erase hj).symm)
  rw [hoff, add_zero]
  congr 1; ext ω; ring

/-! ## Independence Bridge Lemmas -/

section IndepBridge

open ProbabilityTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}

/-- If X is m₁-measurable and m₁ is independent of comap(Y), then IndepFun X Y. -/
theorem indepFun_of_measurable_and_indep
    {m₁ : MeasurableSpace Ω}
    {X Y : Ω → ℝ}
    (hX : @Measurable Ω ℝ m₁ _ X)
    (hindep : @Indep Ω m₁ (MeasurableSpace.comap Y inferInstance) m₀ μ) :
    IndepFun X Y μ := by
  rw [IndepFun_iff_Indep]
  have hle : MeasurableSpace.comap X inferInstance ≤ m₁ := by
    exact MeasurableSpace.comap_le_iff_le_map.mpr (fun _ hs => hX hs)
  exact indep_of_indep_of_le_left hindep hle

/-- If X is F_s-measurable and ΔW is independent of F_t with s ≤ t,
    then IndepFun X ΔW. -/
theorem indepFun_of_earlier_adapted
    {F : SPDE.Filtration Ω ℝ}
    {X ΔW : Ω → ℝ} {s t : ℝ}
    (hX : @Measurable Ω ℝ (F.σ_algebra s) _ X)
    (hst : s ≤ t)
    (hindep : @Indep Ω (F.σ_algebra t)
              (MeasurableSpace.comap ΔW inferInstance) m₀ μ) :
    IndepFun X ΔW μ := by
  have hX_t : @Measurable Ω ℝ (F.σ_algebra t) _ X :=
    hX.mono (F.mono s t hst) le_rfl
  exact indepFun_of_measurable_and_indep hX_t hindep

/-- Product of m-measurable ℝ-valued functions is m-measurable. -/
theorem measurable_mul_of_measurable
    {m : MeasurableSpace Ω}
    {f g : Ω → ℝ}
    (hf : @Measurable Ω ℝ m _ f) (hg : @Measurable Ω ℝ m _ g) :
    @Measurable Ω ℝ m _ (fun ω => f ω * g ω) :=
  hf.mul hg

/-- Subtraction of m-measurable ℝ-valued functions is m-measurable. -/
theorem measurable_sub_of_measurable
    {m : MeasurableSpace Ω}
    {f g : Ω → ℝ}
    (hf : @Measurable Ω ℝ m _ f) (hg : @Measurable Ω ℝ m _ g) :
    @Measurable Ω ℝ m _ (fun ω => f ω - g ω) :=
  hf.sub hg

/-- Square of an m-measurable function is m-measurable. -/
theorem measurable_sq_of_measurable
    {m : MeasurableSpace Ω}
    {f : Ω → ℝ}
    (hf : @Measurable Ω ℝ m _ f) :
    @Measurable Ω ℝ m _ (fun ω => (f ω)^2) :=
  hf.pow_const 2

/-- E[X·Y] = E[X]·E[Y] when X is m₁-measurable and independent of σ(Y). -/
theorem integral_mul_of_indep_sigma_algebra
    {m₁ : MeasurableSpace Ω}
    (_hm₁ : m₁ ≤ m₀)
    {X Y : Ω → ℝ}
    (hX_meas : @Measurable Ω ℝ m₁ _ X)
    (hX_int : Integrable X μ)
    (hY_int : Integrable Y μ)
    (hindep : @Indep Ω m₁ (MeasurableSpace.comap Y inferInstance) m₀ μ)
    [IsProbabilityMeasure μ] :
    ∫ ω, X ω * Y ω ∂μ = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) := by
  have hIndepFun : IndepFun X Y μ := indepFun_of_measurable_and_indep hX_meas hindep
  exact hIndepFun.integral_mul_eq_mul_integral
    hX_int.aestronglyMeasurable hY_int.aestronglyMeasurable

/-- E[X·Y] = 0 when X is m₁-measurable, E[Y] = 0, and m₁ ⊥ σ(Y). -/
theorem integral_mul_zero_of_indep_zero_mean
    {m₁ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ m₀)
    {X Y : Ω → ℝ}
    (hX_meas : @Measurable Ω ℝ m₁ _ X)
    (hX_int : Integrable X μ)
    (hY_int : Integrable Y μ)
    (hindep : @Indep Ω m₁ (MeasurableSpace.comap Y inferInstance) m₀ μ)
    (hY_mean : ∫ ω, Y ω ∂μ = 0)
    [IsProbabilityMeasure μ] :
    ∫ ω, X ω * Y ω ∂μ = 0 := by
  rw [integral_mul_of_indep_sigma_algebra hm₁ hX_meas hX_int hY_int hindep, hY_mean, mul_zero]

/-- If a process is adapted to F, then its value at time t is
    measurable w.r.t. the ambient σ-algebra. -/
theorem adapted_measurable_ambient
    {F : SPDE.Filtration Ω ℝ}
    {X : SPDE.AdaptedProcess F ℝ} (t : ℝ) :
    Measurable (X.process t) :=
  (X.adapted t).mono (F.le_ambient t) le_rfl

/-- An F_s-measurable function is also F_t-measurable for s ≤ t. -/
theorem measurable_of_le
    {F : SPDE.Filtration Ω ℝ}
    {f : Ω → ℝ} {s t : ℝ}
    (hf : @Measurable Ω ℝ (F.σ_algebra s) _ f)
    (hst : s ≤ t) :
    @Measurable Ω ℝ (F.σ_algebra t) _ f :=
  hf.mono (F.mono s t hst) le_rfl

end IndepBridge

/-! ## Set Integral Helpers -/

section SetIntegral

open ProbabilityTheory MeasurableSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}

/-- The indicator of an m-measurable set applied to an m-measurable function
    is m-measurable. -/
theorem measurable_indicator_of_measurable
    {m : MeasurableSpace Ω}
    {g : Ω → ℝ} {A : Set Ω}
    (hg : @Measurable Ω ℝ m _ g)
    (hA : @MeasurableSet Ω m A) :
    @Measurable Ω ℝ m _ (A.indicator g) :=
  hg.indicator hA

/-- For A ∈ F_s, g F_s-measurable, h independent of F_s with E[h] = 0:
    ∫_A g·h dμ = 0. -/
theorem setIntegral_mul_zero_of_adapted_and_indep_zero_mean
    {m : MeasurableSpace Ω}
    (hm : m ≤ m₀)
    {g h : Ω → ℝ} {A : Set Ω}
    (hg : @Measurable Ω ℝ m _ g)
    (hA : @MeasurableSet Ω m A)
    (hg_int : Integrable g (μ.restrict A))
    (hh_int : Integrable h μ)
    (hindep : @Indep Ω m (MeasurableSpace.comap h inferInstance) m₀ μ)
    (hmean : ∫ ω, h ω ∂μ = 0)
    [IsProbabilityMeasure μ] :
    ∫ ω in A, g ω * h ω ∂μ = 0 := by
  rw [← integral_indicator (hm A hA)]
  simp_rw [Set.indicator_mul_left]
  have hig_meas : @Measurable Ω ℝ m _ (A.indicator g) :=
    measurable_indicator_of_measurable hg hA
  have hig_int : Integrable (A.indicator g) μ := by
    rwa [integrable_indicator_iff (hm A hA)]
  exact integral_mul_zero_of_indep_zero_mean hm hig_meas hig_int hh_int hindep hmean

/-- Variant with the factors swapped: ∫_A h·g dμ = 0. -/
theorem setIntegral_mul_zero_of_indep_zero_mean_and_adapted
    {m : MeasurableSpace Ω}
    (hm : m ≤ m₀)
    {g h : Ω → ℝ} {A : Set Ω}
    (hg : @Measurable Ω ℝ m _ g)
    (hA : @MeasurableSet Ω m A)
    (hg_int : Integrable g (μ.restrict A))
    (hh_int : Integrable h μ)
    (hindep : @Indep Ω m (MeasurableSpace.comap h inferInstance) m₀ μ)
    (hmean : ∫ ω, h ω ∂μ = 0)
    [IsProbabilityMeasure μ] :
    ∫ ω in A, h ω * g ω ∂μ = 0 := by
  simp_rw [mul_comm (h _) (g _)]
  exact setIntegral_mul_zero_of_adapted_and_indep_zero_mean hm hg hA hg_int hh_int hindep hmean

/-- For A ∈ F_s and f independent of F_s:
    ∫_A f² dμ = E[f²] · μ(A) -/
theorem setIntegral_sq_of_indep_eq_measure_mul_integral
    {m : MeasurableSpace Ω}
    (hm : m ≤ m₀)
    {f : Ω → ℝ}
    (hf_meas : @Measurable Ω ℝ m₀ _ f)
    (hf_sq_int : Integrable (fun ω => (f ω)^2) μ)
    (hindep : @Indep Ω m (MeasurableSpace.comap f inferInstance) m₀ μ)
    (A : Set Ω) (hA : @MeasurableSet Ω m A)
    [IsProbabilityMeasure μ] [SigmaFinite (μ.trim hm)] :
    ∫ ω in A, (f ω)^2 ∂μ = (μ A).toReal * ∫ ω, (f ω)^2 ∂μ := by
  have hle : MeasurableSpace.comap (fun ω => (f ω)^2) inferInstance ≤
      MeasurableSpace.comap f inferInstance := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨(fun x => x ^ 2) ⁻¹' t, (measurable_id.pow_const 2) ht, rfl⟩
  have hindep_sq : @Indep Ω m (MeasurableSpace.comap (fun ω => (f ω)^2) inferInstance) m₀ μ :=
    indep_of_indep_of_le_right hindep hle
  have hf_sq_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω => (f ω)^2) inferInstance]
      (fun ω => (f ω)^2) :=
    stronglyMeasurable_comap_self _
  have hcomap_le : MeasurableSpace.comap (fun ω => (f ω)^2) inferInstance ≤ m₀ :=
    comap_le_of_measurable' (hf_meas.pow_const 2)
  exact setIntegral_of_indep_eq_measure_mul_integral hcomap_le hm hf_sq_sm hf_sq_int
    hindep_sq.symm A hA

end SetIntegral

end SPDE.Probability
