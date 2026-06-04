/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.ElementaryProcess
import StochasticPDE.ItoCalculus.StochasticIntegration
import Mathlib.Algebra.Order.Chebyshev

/-!
# Textbook Itô Processes

This module separates the mathematical definition of an Itô process from the
construction data used by the long analytic proof.

An `ItoProcess` consists of

* a Brownian motion relative to the working filtration,
* progressively measurable drift and diffusion coefficients,
* a stochastic integral constructed from elementary predictable processes,
* the decomposition `X_t = X_0 + ∫₀ᵗ b_s ds + ∫₀ᵗ σ_s dW_s`,
* progressive measurability of the state process.

`ItoProcessModel` is the older proof-oriented structure. The conversion
`ItoProcess.toModel` is the only boundary between the textbook API and that
implementation.
-/

namespace SPDE

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Brownian motion relative to a specified working filtration. -/
structure BrownianMotionOn (F : Filtration Ω ℝ) (μ : Measure Ω) where
  toBrownianMotion : BrownianMotion Ω μ
  filtration_eq : toBrownianMotion.F = F

namespace BrownianMotionOn

variable {F : Filtration Ω ℝ}

/-- The Brownian sample process. -/
abbrev process (W : BrownianMotionOn F μ) : ℝ → Ω → ℝ :=
  W.toBrownianMotion.process

/-- Brownian motion is adapted to the specified filtration. -/
theorem adapted (W : BrownianMotionOn F μ) (t : ℝ) :
    @Measurable Ω ℝ (F.σ_algebra t) _ (W.process t) := by
  simpa only [W.filtration_eq] using W.toBrownianMotion.toAdapted.adapted t

end BrownianMotionOn

/-- A progressively measurable drift coefficient, locally integrable along
every sample path. -/
structure DriftProcess (F : Filtration Ω ℝ) (μ : Measure Ω) where
  process : ℝ → Ω → ℝ
  progressive : MeasureTheory.ProgMeasurable F process
  jointly_measurable : Measurable (Function.uncurry process)
  locally_integrable : ∀ ω t, 0 ≤ t →
    IntegrableOn (fun s => process s ω) (Set.Icc 0 t) volume

namespace DriftProcess

variable {F : Filtration Ω ℝ}

/-- Progressive measurability implies adaptedness. -/
theorem adapted (b : DriftProcess F μ) (t : ℝ) :
    @Measurable Ω ℝ (F.σ_algebra t) _ (b.process t) :=
  (b.progressive.stronglyAdapted t).measurable

end DriftProcess

/-- A progressively measurable Itô integrand that is locally square-integrable
on product space. -/
structure ItoIntegrand (F : Filtration Ω ℝ) (μ : Measure Ω) where
  process : ℝ → Ω → ℝ
  progressive : MeasureTheory.ProgMeasurable F process
  jointly_measurable : Measurable (Function.uncurry process)
  locally_square_integrable : ∀ t, 0 ≤ t →
    Integrable (fun p : ℝ × Ω => (process p.1 p.2) ^ 2)
      ((volume.restrict (Set.Icc 0 t)).prod μ)

namespace ItoIntegrand

variable {F : Filtration Ω ℝ}

/-- Progressive measurability implies adaptedness. -/
theorem adapted (σ : ItoIntegrand F μ) (t : ℝ) :
    @Measurable Ω ℝ (F.σ_algebra t) _ (σ.process t) :=
  (σ.progressive.stronglyAdapted t).measurable

/-- The integrated square is integrable as a random variable. -/
theorem squareIntegral_integrable [SFinite μ] (σ : ItoIntegrand F μ)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => ∫ s in Set.Icc 0 t, (σ.process s ω)^2 ∂volume) μ :=
  (σ.locally_square_integrable t ht).integral_prod_right

end ItoIntegrand

/-- The stochastic integral of an Itô integrand against Brownian motion.

The approximating sequence is expressed with textbook elementary predictable
processes. The convergence fields are the construction certificate used by
the existing analytic development. -/
structure StochasticIntegral (F : Filtration Ω ℝ) (μ : Measure Ω)
    (W : BrownianMotionOn F μ) (σ : ItoIntegrand F μ) where
  process : ℝ → Ω → ℝ
  process_sq_integrable : ∀ t, 0 ≤ t →
    Integrable (fun ω => (process t ω) ^ 2) μ
  approximants : ℕ → ElementaryPredictableProcess F
  integral_L2_tendsto : ∀ t, 0 ≤ t →
    Filter.Tendsto
      (fun n => ∫ ω,
        ((approximants n).stochasticIntegral_at W.toBrownianMotion t ω -
          process t ω)^2 ∂μ)
      Filter.atTop (nhds 0)
  isometry_tendsto : ∀ t, 0 ≤ t →
    Filter.Tendsto
      (fun n => ∫ ω,
        ((approximants n).stochasticIntegral_at W.toBrownianMotion t ω)^2 ∂μ)
      Filter.atTop
      (nhds (∫ ω, (∫ s in Set.Icc 0 t, (σ.process s ω)^2 ∂volume) ∂μ))
  integrand_L2_tendsto : ∀ t, 0 ≤ t →
    Filter.Tendsto
      (fun n => ∫ ω, (∫ s in Set.Icc 0 t,
        ((approximants n).valueAtTime s ω - σ.process s ω)^2 ∂volume) ∂μ)
      Filter.atTop (nhds 0)
  ae_tendsto : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ,
    Filter.Tendsto
      (fun n => (approximants n).stochasticIntegral_at W.toBrownianMotion t ω)
      Filter.atTop (nhds (process t ω))

namespace StochasticIntegral

variable {F : Filtration Ω ℝ} {W : BrownianMotionOn F μ}
  {σ : ItoIntegrand F μ}

/-- The stochastic-integral process is strongly measurable modulo null sets. -/
theorem process_aestronglyMeasurable [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ) (t : ℝ) (ht : 0 ≤ t) :
    AEStronglyMeasurable (I.process t) μ := by
  apply aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun n => (I.approximants n).stochasticIntegral_at W.toBrownianMotion t)
  · intro n
    exact (SimpleProcess.stochasticIntegral_at_integrable
      (I.approximants n).toSimpleProcess W.toBrownianMotion
      (fun i => by
        simpa only [W.filtration_eq] using
          (I.approximants n).toSimpleProcess_adapted i)
      (I.approximants n).toSimpleProcess_bounded
      (I.approximants n).toSimpleProcess_times_nonneg t ht).aestronglyMeasurable
  · exact I.ae_tendsto t ht

/-- Square integrability implies integrability on the probability space. -/
theorem process_integrable [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (I.process t) μ := by
  have hsq := I.process_sq_integrable t ht
  refine (hsq.add (integrable_const 1)).mono'
    (I.process_aestronglyMeasurable t ht) ?_
  filter_upwards with ω
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|I.process t ω| - 1), sq_abs (I.process t ω),
    abs_nonneg (I.process t ω)]

/-- The original process and each elementary approximation differ by an
integrable square. -/
theorem approximant_sub_process_sq_integrable [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω =>
      ((I.approximants n).stochasticIntegral_at W.toBrownianMotion t ω -
        I.process t ω) ^ 2) μ := by
  exact SimpleProcess.stochasticIntegral_at_sub_sq_integrable
    (I.approximants n).toSimpleProcess W.toBrownianMotion
    (fun i => by
      simpa only [W.filtration_eq] using
        (I.approximants n).toSimpleProcess_adapted i)
    (I.approximants n).toSimpleProcess_bounded
    (I.approximants n).toSimpleProcess_times_nonneg
    (I.process t) (I.process_integrable t ht)
    (I.process_sq_integrable t ht) t ht

/-- The process of the `n`th elementary stochastic-integral approximation. -/
noncomputable def approximantIntegrator
    (I : StochasticIntegral F μ W σ) (n : ℕ) :
    SimpleProcess.IntegratorProcess Ω :=
  ⟨fun t => (I.approximants n).stochasticIntegral_at W.toBrownianMotion t⟩

/-- The limiting stochastic-integral process, regarded as an integrator. -/
abbrev integrator (I : StochasticIntegral F μ W σ) :
    SimpleProcess.IntegratorProcess Ω :=
  ⟨I.process⟩

/-- A fixed bounded elementary multiplier carries the defining elementary
approximations of an Itô integral to the corresponding composed finite sum in
`L²`. -/
theorem integralAgainst_approximants_L2_tendsto
    [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ)
    (H : SimpleProcess F)
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (t : ℝ) (ht : 0 ≤ t) :
    Filter.Tendsto
      (fun n => ∫ ω,
        (H.integralAgainst (I.approximantIntegrator n) t ω -
          H.integralAgainst I.integrator t ω) ^ 2 ∂μ)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC_nonneg, hC⟩ := H.valueAtTime_uniform_bounded hH_bdd
  let err : ℕ → ℝ → Ω → ℝ := fun n u ω =>
    (I.approximants n).stochasticIntegral_at W.toBrownianMotion u ω -
      I.process u ω
  let term : ℕ → Fin H.n → Ω → ℝ := fun n i ω =>
    if hi : (i : ℕ) + 1 < H.n then
      H.values i ω *
        (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
         err n (min (H.times i) t) ω)
    else 0
  have hrewrite : ∀ n ω,
      H.integralAgainst (I.approximantIntegrator n) t ω -
          H.integralAgainst I.integrator t ω =
        ∑ i : Fin H.n, term n i ω := by
    intro n ω
    simp only [SimpleProcess.integralAgainst, approximantIntegrator,
      term, err, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (i : ℕ) + 1 < H.n
    · simp only [dif_pos hi]
      ring
    · simp only [dif_neg hi, sub_zero]
  have herr_sq_int : ∀ n u, 0 ≤ u →
      Integrable (fun ω => (err n u ω) ^ 2) μ := by
    intro n u hu
    exact I.approximant_sub_process_sq_integrable n u hu
  have hterm_bound : ∀ n i ω,
      (term n i ω) ^ 2 ≤
        if hi : (i : ℕ) + 1 < H.n then
          2 * C ^ 2 *
            ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
             (err n (min (H.times i) t) ω) ^ 2)
        else 0 := by
    intro n i ω
    by_cases hi : (i : ℕ) + 1 < H.n
    · simp only [term, dif_pos hi]
      have hval : |H.values i ω| ≤ C :=
        (H.valueAtTime_partition_time i hi ▸ hC (H.times i) ω)
      have hval_sq : (H.values i ω) ^ 2 ≤ C ^ 2 := by
        nlinarith [sq_abs (H.values i ω), abs_nonneg (H.values i ω)]
      have hdiff : (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
          err n (min (H.times i) t) ω) ^ 2 ≤
          2 * ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
            (err n (min (H.times i) t) ω) ^ 2) := by
        nlinarith [sq_nonneg
          (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω +
           err n (min (H.times i) t) ω)]
      rw [mul_pow]
      have hfirst := mul_le_mul_of_nonneg_right hval_sq (sq_nonneg
        (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
         err n (min (H.times i) t) ω))
      have hsecond := mul_le_mul_of_nonneg_left hdiff (sq_nonneg C)
      nlinarith
    · simp [term, hi]
  have hupper_tendsto : Filter.Tendsto
      (fun n => (H.n : ℝ) * ∑ i : Fin H.n,
        if hi : (i : ℕ) + 1 < H.n then
          2 * C ^ 2 *
            ((∫ ω, (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 ∂μ) +
             (∫ ω, (err n (min (H.times i) t) ω) ^ 2 ∂μ))
        else 0)
      Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto
        (fun n => ∑ i : Fin H.n,
          if hi : (i : ℕ) + 1 < H.n then
            2 * C ^ 2 *
              ((∫ ω, (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 ∂μ) +
               (∫ ω, (err n (min (H.times i) t) ω) ^ 2 ∂μ))
          else 0)
        Filter.atTop (nhds 0) := by
      have hsum' := tendsto_finset_sum (s := Finset.univ)
        (f := fun i : Fin H.n => fun n =>
          if hi : (i : ℕ) + 1 < H.n then
            2 * C ^ 2 *
              ((∫ ω, (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 ∂μ) +
               (∫ ω, (err n (min (H.times i) t) ω) ^ 2 ∂μ))
          else 0)
        (a := fun _ => (0 : ℝ)) (x := Filter.atTop) (by
          intro i _
          by_cases hi : (i : ℕ) + 1 < H.n
          · simp only [dif_pos hi]
            have hu1 : 0 ≤ min (H.times ⟨(i : ℕ) + 1, hi⟩) t :=
              le_min (hH_nn _) ht
            have hu0 : 0 ≤ min (H.times i) t := le_min (hH_nn i) ht
            have h1 := I.integral_L2_tendsto
              (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) hu1
            have h0 := I.integral_L2_tendsto (min (H.times i) t) hu0
            simpa [err, mul_zero] using
              tendsto_const_nhds.mul (h1.add h0)
          · simp only [dif_neg hi]
            exact tendsto_const_nhds)
      simpa using hsum'
    simpa [mul_zero] using tendsto_const_nhds.mul hsum
  apply squeeze_zero (g := fun n => (H.n : ℝ) * ∑ i : Fin H.n,
    if hi : (i : ℕ) + 1 < H.n then
      2 * C ^ 2 *
        ((∫ ω, (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 ∂μ) +
         (∫ ω, (err n (min (H.times i) t) ω) ^ 2 ∂μ))
    else 0)
  · intro n
    exact integral_nonneg fun ω => sq_nonneg _
  · intro n
    rw [show (fun ω =>
        (H.integralAgainst (I.approximantIntegrator n) t ω -
          H.integralAgainst I.integrator t ω) ^ 2) =
        (fun ω => (∑ i : Fin H.n, term n i ω) ^ 2) by
      ext ω
      rw [hrewrite]]
    have hpoint : ∀ ω,
        (∑ i : Fin H.n, term n i ω) ^ 2 ≤
          (H.n : ℝ) * ∑ i : Fin H.n,
            (if hi : (i : ℕ) + 1 < H.n then
              2 * C ^ 2 *
                ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
                 (err n (min (H.times i) t) ω) ^ 2)
            else 0) := by
      intro ω
      calc
        (∑ i : Fin H.n, term n i ω) ^ 2
            ≤ (H.n : ℝ) * ∑ i : Fin H.n, (term n i ω) ^ 2 := by
              simpa using (@sq_sum_le_card_mul_sum_sq
                (Fin H.n) ℝ _ _ _ _ Finset.univ (fun i => term n i ω))
        _ ≤ (H.n : ℝ) * ∑ i : Fin H.n,
            (if hi : (i : ℕ) + 1 < H.n then
              2 * C ^ 2 *
                ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
                 (err n (min (H.times i) t) ω) ^ 2)
            else 0) := by
              apply mul_le_mul_of_nonneg_left
              · exact Finset.sum_le_sum fun i _ => hterm_bound n i ω
              · positivity
    have hupper_int : Integrable (fun ω =>
        (H.n : ℝ) * ∑ i : Fin H.n,
          (if hi : (i : ℕ) + 1 < H.n then
            2 * C ^ 2 *
              ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
               (err n (min (H.times i) t) ω) ^ 2)
          else 0)) μ := by
      apply Integrable.const_mul
      apply integrable_finset_sum
      intro i _
      by_cases hi : (i : ℕ) + 1 < H.n
      · simp only [dif_pos hi]
        exact ((herr_sq_int n _ (le_min (hH_nn _) ht)).add
          (herr_sq_int n _ (le_min (hH_nn i) ht))).const_mul _
      · simp only [dif_neg hi]
        exact integrable_zero _ _ μ
    calc
      ∫ ω, (∑ i : Fin H.n, term n i ω) ^ 2 ∂μ
          ≤ ∫ ω, (H.n : ℝ) * ∑ i : Fin H.n,
              (if hi : (i : ℕ) + 1 < H.n then
                2 * C ^ 2 *
                  ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
                   (err n (min (H.times i) t) ω) ^ 2)
              else 0) ∂μ :=
            integral_mono_of_nonneg
              (ae_of_all _ fun ω => sq_nonneg _) hupper_int
              (ae_of_all _ hpoint)
      _ = (H.n : ℝ) * ∑ i : Fin H.n,
          if hi : (i : ℕ) + 1 < H.n then
            2 * C ^ 2 *
              ((∫ ω, (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 ∂μ) +
               (∫ ω, (err n (min (H.times i) t) ω) ^ 2 ∂μ))
          else 0 := by
            rw [integral_const_mul]
            rw [integral_finset_sum]
            · apply congrArg ((H.n : ℝ) * ·)
              apply Finset.sum_congr rfl
              intro i _
              by_cases hi : (i : ℕ) + 1 < H.n
              · simp only [dif_pos hi]
                rw [integral_const_mul,
                  integral_add
                    (herr_sq_int n _ (le_min (hH_nn _) ht))
                    (herr_sq_int n _ (le_min (hH_nn i) ht))]
              · simp [hi]
            · intro i _
              by_cases hi : (i : ℕ) + 1 < H.n
              · simp only [dif_pos hi]
                exact ((herr_sq_int n _ (le_min (hH_nn _) ht)).add
                  (herr_sq_int n _ (le_min (hH_nn i) ht))).const_mul _
              · simp only [dif_neg hi]
                exact integrable_zero _ _ μ
  · exact hupper_tendsto

/-- The squared error in the elementary-multiplier approximation is
integrable. -/
theorem integralAgainst_approximant_sub_sq_integrable
    [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ)
    (H : SimpleProcess F)
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω =>
      (H.integralAgainst (I.approximantIntegrator n) t ω -
        H.integralAgainst I.integrator t ω) ^ 2) μ := by
  obtain ⟨C, _, hC⟩ := H.valueAtTime_uniform_bounded hH_bdd
  let err : ℝ → Ω → ℝ := fun u ω =>
    (I.approximants n).stochasticIntegral_at W.toBrownianMotion u ω -
      I.process u ω
  let term : Fin H.n → Ω → ℝ := fun i ω =>
    if hi : (i : ℕ) + 1 < H.n then
      H.values i ω *
        (err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
         err (min (H.times i) t) ω)
    else 0
  have hrewrite : ∀ ω,
      H.integralAgainst (I.approximantIntegrator n) t ω -
          H.integralAgainst I.integrator t ω =
        ∑ i : Fin H.n, term i ω := by
    intro ω
    simp only [SimpleProcess.integralAgainst, approximantIntegrator,
      term, err, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (i : ℕ) + 1 < H.n
    · simp only [dif_pos hi]
      ring
    · simp only [dif_neg hi, sub_zero]
  have herr_sq_int : ∀ u, 0 ≤ u →
      Integrable (fun ω => (err u ω) ^ 2) μ := by
    intro u hu
    exact I.approximant_sub_process_sq_integrable n u hu
  have hupper_int : Integrable (fun ω =>
      (H.n : ℝ) * ∑ i : Fin H.n,
        if hi : (i : ℕ) + 1 < H.n then
          2 * C ^ 2 *
            ((err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
             (err (min (H.times i) t) ω) ^ 2)
        else 0) μ := by
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro i _
    by_cases hi : (i : ℕ) + 1 < H.n
    · simp only [dif_pos hi]
      exact ((herr_sq_int _ (le_min (hH_nn _) ht)).add
        (herr_sq_int _ (le_min (hH_nn i) ht))).const_mul _
    · simp only [dif_neg hi]
      exact integrable_zero _ _ μ
  have hlower_asm : AEStronglyMeasurable (fun ω =>
      (H.integralAgainst (I.approximantIntegrator n) t ω -
        H.integralAgainst I.integrator t ω) ^ 2) μ := by
    have hsum_asm : AEStronglyMeasurable
        (fun ω => ∑ i : Fin H.n, term i ω) μ := by
      exact (Finset.aestronglyMeasurable_sum (μ := μ) Finset.univ
        (f := fun (i : Fin H.n) (ω : Ω) => term i ω)
        (fun i _ => by
          by_cases hi : (i : ℕ) + 1 < H.n
          · dsimp only [term]
            simp only [hi]
            have hu1 : 0 ≤ min (H.times ⟨(i : ℕ) + 1, hi⟩) t :=
              le_min (hH_nn _) ht
            have hu0 : 0 ≤ min (H.times i) t := le_min (hH_nn i) ht
            have hI1 : AEStronglyMeasurable
                (err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t)) μ :=
              (SimpleProcess.stochasticIntegral_at_integrable
                (I.approximants n).toSimpleProcess W.toBrownianMotion
                (fun j => by
                  simpa only [W.filtration_eq] using
                    (I.approximants n).toSimpleProcess_adapted j)
                (I.approximants n).toSimpleProcess_bounded
                (I.approximants n).toSimpleProcess_times_nonneg _ hu1
              ).aestronglyMeasurable.sub
                (I.process_aestronglyMeasurable _ hu1)
            have hI0 : AEStronglyMeasurable (err (min (H.times i) t)) μ :=
              (SimpleProcess.stochasticIntegral_at_integrable
                (I.approximants n).toSimpleProcess W.toBrownianMotion
                (fun j => by
                  simpa only [W.filtration_eq] using
                    (I.approximants n).toSimpleProcess_adapted j)
                (I.approximants n).toSimpleProcess_bounded
                (I.approximants n).toSimpleProcess_times_nonneg _ hu0
              ).aestronglyMeasurable.sub
                (I.process_aestronglyMeasurable _ hu0)
            exact (H.adapted i).aestronglyMeasurable.mul (hI1.sub hI0)
          · dsimp only [term]
            simp only [hi]
            exact aestronglyMeasurable_const)).congr
        (ae_of_all _ fun ω => Finset.sum_apply ω Finset.univ _)
    exact (hsum_asm.pow 2).congr (ae_of_all _ fun ω =>
      congrArg (fun x : ℝ => x ^ 2) (hrewrite ω).symm)
  apply hupper_int.mono' hlower_asm
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hrewrite]
  calc
    (∑ i : Fin H.n, term i ω) ^ 2
        ≤ (H.n : ℝ) * ∑ i : Fin H.n, (term i ω) ^ 2 := by
          simpa using (@sq_sum_le_card_mul_sum_sq
            (Fin H.n) ℝ _ _ _ _ Finset.univ (fun i => term i ω))
    _ ≤ (H.n : ℝ) * ∑ i : Fin H.n,
        (if hi : (i : ℕ) + 1 < H.n then
          2 * C ^ 2 *
            ((err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
             (err (min (H.times i) t) ω) ^ 2)
        else 0) := by
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro i _
        by_cases hi : (i : ℕ) + 1 < H.n
        · simp only [term, dif_pos hi]
          have hval : |H.values i ω| ≤ C :=
            (H.valueAtTime_partition_time i hi ▸ hC (H.times i) ω)
          have hval_sq : (H.values i ω) ^ 2 ≤ C ^ 2 := by
            nlinarith [sq_abs (H.values i ω), abs_nonneg (H.values i ω)]
          have hdiff : (err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
              err (min (H.times i) t) ω) ^ 2 ≤
              2 * ((err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
                (err (min (H.times i) t) ω) ^ 2) := by
            nlinarith [sq_nonneg
              (err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω +
               err (min (H.times i) t) ω)]
          rw [mul_pow]
          have hfirst := mul_le_mul_of_nonneg_right hval_sq (sq_nonneg
            (err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
             err (min (H.times i) t) ω))
          have hsecond := mul_le_mul_of_nonneg_left hdiff (sq_nonneg C)
          nlinarith
        · simp [term, hi]
      · positivity

/-- A bounded simple-process integral against the constructed martingale part
is strongly measurable. -/
theorem integralAgainst_aestronglyMeasurable
    [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ)
    (H : SimpleProcess F)
    (hH_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (t : ℝ) (ht : 0 ≤ t) :
    AEStronglyMeasurable (H.integralAgainst I.integrator t) μ := by
  unfold SimpleProcess.integralAgainst
  exact (Finset.aestronglyMeasurable_sum (μ := μ) Finset.univ
    (f := fun (i : Fin H.n) ω =>
      if hi : (i : ℕ) + 1 < H.n then
        H.values i ω *
          (I.process (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
           I.process (min (H.times i) t) ω)
      else 0)
    (fun i _ => by
      by_cases hi : (i : ℕ) + 1 < H.n
      · simp only [dif_pos hi]
        exact (H.adapted i).aestronglyMeasurable.mul
          ((I.process_aestronglyMeasurable _
              (le_min (hH_nn _) ht)).sub
            (I.process_aestronglyMeasurable _
              (le_min (hH_nn i) ht)))
      · simp only [dif_neg hi]
        exact aestronglyMeasurable_const)).congr
    (ae_of_all _ fun ω => Finset.sum_apply ω Finset.univ _)

/-- A bounded simple-process integral against the constructed martingale part
is square-integrable. -/
theorem integralAgainst_sq_integrable
    [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ)
    (H : SimpleProcess F)
    (hH_adapted : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.toBrownianMotion.F.σ_algebra (H.times i)) _
        (H.values i))
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => (H.integralAgainst I.integrator t ω) ^ 2) μ := by
  let K := (I.approximants 0).toSimpleProcess
  let S := H.mergedProductProcess K
  have hS_sq : Integrable
      (fun ω => (S.stochasticIntegral_at W.toBrownianMotion t ω) ^ 2) μ := by
    simpa using SimpleProcess.stochasticIntegral_at_sub_sq_integrable
      S W.toBrownianMotion
      (H.mergedProductProcess_adapted_BM K W.toBrownianMotion
        hH_adapted (fun i => by
          simpa only [W.filtration_eq] using
            (I.approximants 0).toSimpleProcess_adapted i))
      (H.mergedProductProcess_bounded K hH_bdd
        (I.approximants 0).toSimpleProcess_bounded)
      (H.mergedProductProcess_nonneg_times K hH_nn
        (I.approximants 0).toSimpleProcess_times_nonneg)
      (fun _ => 0) (integrable_zero _ _ μ)
      (by simp) t ht
  have hdiff := I.integralAgainst_approximant_sub_sq_integrable
    H hH_bdd hH_nn 0 t ht
  have hupper : Integrable (fun ω =>
      2 * (S.stochasticIntegral_at W.toBrownianMotion t ω) ^ 2 +
      2 * (H.integralAgainst (I.approximantIntegrator 0) t ω -
        H.integralAgainst I.integrator t ω) ^ 2) μ :=
    (hS_sq.const_mul 2).add (hdiff.const_mul 2)
  apply hupper.mono'
    ((I.integralAgainst_aestronglyMeasurable H hH_nn t ht).pow 2)
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hS : S.stochasticIntegral_at W.toBrownianMotion t ω =
      H.integralAgainst (I.approximantIntegrator 0) t ω := by
    simpa only [S, K, StochasticIntegral.approximantIntegrator] using
      H.mergedProductProcess_stochasticIntegral_at K W.toBrownianMotion t ω
  rw [hS]
  change (H.integralAgainst I.integrator t ω) ^ 2 ≤
    2 * (H.integralAgainst (I.approximantIntegrator 0) t ω) ^ 2 +
      2 * (H.integralAgainst (I.approximantIntegrator 0) t ω -
        H.integralAgainst I.integrator t ω) ^ 2
  nlinarith [sq_nonneg
    (2 * H.integralAgainst (I.approximantIntegrator 0) t ω -
      H.integralAgainst I.integrator t ω)]

end StochasticIntegral

/-- A textbook Itô integral, defined pointwise in time by `L²` completion of
bounded elementary predictable integrals.

Unlike the stronger implementation certificate `StochasticIntegral`, the
approximating sequence may depend on the terminal time. This is the standard
pointwise construction and is closed under `L²` limits. -/
structure TextbookStochasticIntegral (F : Filtration Ω ℝ) (μ : Measure Ω)
    (W : BrownianMotionOn F μ) (integrand : ℝ → Ω → ℝ) where
  process : ℝ → Ω → ℝ
  approximation : ∀ t, 0 ≤ t →
    ∃ approximants : ℕ → SimpleProcess F,
      (∀ n i, @Measurable Ω ℝ
        (W.toBrownianMotion.F.σ_algebra ((approximants n).times i)) _
        ((approximants n).values i)) ∧
      (∀ n i, ∃ C : ℝ, ∀ ω, |(approximants n).values i ω| ≤ C) ∧
      (∀ n i, 0 ≤ (approximants n).times i) ∧
      Filter.Tendsto
        (fun n => ∫ ω,
          ((approximants n).stochasticIntegral_at W.toBrownianMotion t ω -
            process t ω) ^ 2 ∂μ)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n => ∫ ω, ∫ s in Set.Icc 0 t,
          ((approximants n).valueAtTime s ω - integrand s ω) ^ 2
          ∂volume ∂μ)
        Filter.atTop (nhds 0) ∧
      (∀ n, Integrable (fun ω =>
        ((approximants n).stochasticIntegral_at W.toBrownianMotion t ω -
          process t ω) ^ 2) μ) ∧
      (∀ n, Integrable (fun p : ℝ × Ω =>
        ((approximants n).valueAtTime p.1 p.2 -
          integrand p.1 p.2) ^ 2)
        ((volume.restrict (Set.Icc 0 t)).prod μ))

namespace TextbookStochasticIntegral

variable {F : Filtration Ω ℝ} {W : BrownianMotionOn F μ}
  {integrand : ℝ → Ω → ℝ}

/-- A strong global stochastic-integral construction is, in particular, a
textbook pointwise `L²` stochastic integral. -/
noncomputable def ofStochasticIntegral {σ : ItoIntegrand F μ}
    [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ) :
    TextbookStochasticIntegral F μ W σ.process where
  process := I.process
  approximation := by
    intro t ht
    refine ⟨fun n => (I.approximants n).toSimpleProcess,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n i
      simpa only [W.filtration_eq] using
        (I.approximants n).toSimpleProcess_adapted i
    · exact fun n => (I.approximants n).toSimpleProcess_bounded
    · exact fun n => (I.approximants n).toSimpleProcess_times_nonneg
    · simpa [ElementaryPredictableProcess.stochasticIntegral_at] using
        I.integral_L2_tendsto t ht
    · simpa [ElementaryPredictableProcess.valueAtTime] using
        I.integrand_L2_tendsto t ht
    · exact fun n => I.approximant_sub_process_sq_integrable n t ht
    · intro n
      obtain ⟨Cn, _, hCn⟩ :=
        (I.approximants n).toSimpleProcess.valueAtTime_uniform_bounded
          (I.approximants n).toSimpleProcess_bounded
      simpa [ElementaryPredictableProcess.valueAtTime] using
        diff_sq_integrable_prod
          (SimpleProcess.valueAtTime_jointly_measurable
            (I.approximants n).toSimpleProcess)
          σ.jointly_measurable ⟨Cn, hCn⟩
          (σ.locally_square_integrable t ht)

/-- Elementary stochastic associativity lifted through the defining
approximations of the inner Itô integral. -/
noncomputable def ofElementaryMultiplier
    [IsProbabilityMeasure μ] {σ : ItoIntegrand F μ}
    (I : StochasticIntegral F μ W σ)
    (H : SimpleProcess F)
    (hH_adapted : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.toBrownianMotion.F.σ_algebra (H.times i)) _
        (H.values i))
    (hH_bounded : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_nonneg : ∀ i : Fin H.n, 0 ≤ H.times i) :
    TextbookStochasticIntegral F μ W
      (fun t ω => H.valueAtTime t ω * σ.process t ω) where
  process := fun t ω => H.integralAgainst I.integrator t ω
  approximation := by
    intro t ht
    let approx : ℕ → SimpleProcess F := fun n =>
      H.mergedProductProcess (I.approximants n).toSimpleProcess
    refine ⟨approx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      exact H.mergedProductProcess_adapted_BM
        (I.approximants n).toSimpleProcess W.toBrownianMotion
        hH_adapted (fun i => by
          simpa only [W.filtration_eq] using
            (I.approximants n).toSimpleProcess_adapted i)
    · intro n
      exact H.mergedProductProcess_bounded
        (I.approximants n).toSimpleProcess hH_bounded
        (I.approximants n).toSimpleProcess_bounded
    · intro n
      exact H.mergedProductProcess_nonneg_times
        (I.approximants n).toSimpleProcess hH_nonneg
        (I.approximants n).toSimpleProcess_times_nonneg
    · have hconv := I.integralAgainst_approximants_L2_tendsto
        H hH_bounded hH_nonneg t ht
      simpa only [approx, StochasticIntegral.approximantIntegrator,
        SimpleProcess.mergedProductProcess_stochasticIntegral_at] using hconv
    · obtain ⟨C, hC_nonneg, hC⟩ :=
        H.valueAtTime_uniform_bounded hH_bounded
      let baseError : ℕ → Ω → ℝ := fun n ω =>
        ∫ s in Set.Icc 0 t,
          ((I.approximants n).valueAtTime s ω - σ.process s ω) ^ 2
          ∂volume
      have hbase_int : ∀ n, Integrable (baseError n) μ := by
        intro n
        obtain ⟨Cn, _, hCn⟩ :=
          (I.approximants n).toSimpleProcess.valueAtTime_uniform_bounded
            (I.approximants n).toSimpleProcess_bounded
        have hprod := diff_sq_integrable_prod
          (f := fun s ω =>
            (I.approximants n).toSimpleProcess.valueAtTime s ω)
          (g := σ.process)
          (SimpleProcess.valueAtTime_jointly_measurable
            (I.approximants n).toSimpleProcess)
          σ.jointly_measurable
          ⟨Cn, hCn⟩
          (σ.locally_square_integrable t ht)
        simpa [baseError, ElementaryPredictableProcess.valueAtTime] using
          hprod.integral_prod_right
      have hupper : Filter.Tendsto
          (fun n => C ^ 2 * ∫ ω, baseError n ω ∂μ)
          Filter.atTop (nhds 0) := by
        simpa [baseError, mul_zero,
          ElementaryPredictableProcess.valueAtTime] using
          tendsto_const_nhds.mul (I.integrand_L2_tendsto t ht)
      apply squeeze_zero
      · intro n
        exact integral_nonneg fun ω => integral_nonneg fun s => sq_nonneg _
      · intro n
        obtain ⟨Cn, _, hCn⟩ :=
          (I.approximants n).toSimpleProcess.valueAtTime_uniform_bounded
            (I.approximants n).toSimpleProcess_bounded
        have hprod := diff_sq_integrable_prod
          (f := fun s ω =>
            (I.approximants n).toSimpleProcess.valueAtTime s ω)
          (g := σ.process)
          (SimpleProcess.valueAtTime_jointly_measurable
            (I.approximants n).toSimpleProcess)
          σ.jointly_measurable
          ⟨Cn, hCn⟩
          (σ.locally_square_integrable t ht)
        have hpoint : ∀ᵐ ω ∂μ,
            ∫ s in Set.Icc 0 t,
              ((approx n).valueAtTime s ω -
                H.valueAtTime s ω * σ.process s ω) ^ 2 ∂volume ≤
              C ^ 2 * baseError n ω := by
          filter_upwards [hprod.prod_left_ae] with ω hpath
          have hdom : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
              ((approx n).valueAtTime s ω -
                H.valueAtTime s ω * σ.process s ω) ^ 2 ≤
                C ^ 2 *
                  ((I.approximants n).toSimpleProcess.valueAtTime s ω -
                    σ.process s ω) ^ 2 := by
            filter_upwards with s
            rw [SimpleProcess.mergedProductProcess_valueAtTime]
            have hv := hC s ω
            have hv_sq : (H.valueAtTime s ω) ^ 2 ≤ C ^ 2 := by
              nlinarith [sq_abs (H.valueAtTime s ω),
                abs_nonneg (H.valueAtTime s ω)]
            have heq_left :
                (H.valueAtTime s ω *
                    (I.approximants n).toSimpleProcess.valueAtTime s ω -
                  H.valueAtTime s ω * σ.process s ω) ^ 2 =
                  (H.valueAtTime s ω) ^ 2 *
                    ((I.approximants n).toSimpleProcess.valueAtTime s ω -
                      σ.process s ω) ^ 2 := by ring
            rw [heq_left]
            exact mul_le_mul_of_nonneg_right hv_sq (sq_nonneg _)
          have hdom_int : Integrable
              (fun s => C ^ 2 *
                ((I.approximants n).toSimpleProcess.valueAtTime s ω -
                  σ.process s ω) ^ 2)
              (volume.restrict (Set.Icc 0 t)) :=
            hpath.const_mul _
          have hlower_asm : AEStronglyMeasurable
              (fun s => ((approx n).valueAtTime s ω -
                H.valueAtTime s ω * σ.process s ω) ^ 2)
              (volume.restrict (Set.Icc 0 t)) := by
            have happ_meas : Measurable (fun s => (approx n).valueAtTime s ω) :=
              (SimpleProcess.valueAtTime_jointly_measurable (approx n)).comp
                (measurable_id.prodMk measurable_const)
            have hH_meas : Measurable (fun s => H.valueAtTime s ω) :=
              H.valueAtTime_jointly_measurable.comp
                (measurable_id.prodMk measurable_const)
            have hσ_meas : Measurable (fun s => σ.process s ω) :=
              σ.jointly_measurable.comp (measurable_id.prodMk measurable_const)
            exact ((happ_meas.sub (hH_meas.mul hσ_meas)).pow_const 2)
              |>.aestronglyMeasurable
          have hlower_int : Integrable
              (fun s => ((approx n).valueAtTime s ω -
                H.valueAtTime s ω * σ.process s ω) ^ 2)
              (volume.restrict (Set.Icc 0 t)) :=
            hdom_int.mono' hlower_asm (by
              filter_upwards [hdom] with s hs
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact hs)
          calc
            ∫ s in Set.Icc 0 t,
                ((approx n).valueAtTime s ω -
                  H.valueAtTime s ω * σ.process s ω) ^ 2 ∂volume
                ≤ ∫ s in Set.Icc 0 t, C ^ 2 *
                    ((I.approximants n).valueAtTime s ω -
                      σ.process s ω) ^ 2 ∂volume :=
                  integral_mono_ae hlower_int hdom_int hdom
            _ = C ^ 2 * baseError n ω := by
                  rw [MeasureTheory.integral_const_mul]
        have hupper_int : Integrable (fun ω => C ^ 2 * baseError n ω) μ :=
          (hbase_int n).const_mul _
        exact integral_mono_of_nonneg
          (ae_of_all _ fun ω => integral_nonneg fun s => sq_nonneg _)
          hupper_int hpoint
      · simpa [integral_const_mul] using hupper
    · intro n
      simpa only [approx, StochasticIntegral.approximantIntegrator,
        SimpleProcess.mergedProductProcess_stochasticIntegral_at] using
        I.integralAgainst_approximant_sub_sq_integrable
          H hH_bounded hH_nonneg n t ht
    · intro n
      obtain ⟨C, _, hC⟩ :=
        H.valueAtTime_uniform_bounded hH_bounded
      obtain ⟨Cn, _, hCn⟩ :=
        (I.approximants n).toSimpleProcess.valueAtTime_uniform_bounded
          (I.approximants n).toSimpleProcess_bounded
      have hbase := diff_sq_integrable_prod
        (f := fun s ω =>
          (I.approximants n).toSimpleProcess.valueAtTime s ω)
        (g := σ.process)
        (SimpleProcess.valueAtTime_jointly_measurable
          (I.approximants n).toSimpleProcess)
        σ.jointly_measurable ⟨Cn, hCn⟩
        (σ.locally_square_integrable t ht)
      apply (hbase.const_mul (C ^ 2)).mono'
      · exact (((SimpleProcess.valueAtTime_jointly_measurable (approx n)).sub
          (H.valueAtTime_jointly_measurable.mul σ.jointly_measurable)).pow_const 2)
          |>.aestronglyMeasurable
      · filter_upwards with p
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        rw [SimpleProcess.mergedProductProcess_valueAtTime]
        have hv := hC p.1 p.2
        have hv_sq : (H.valueAtTime p.1 p.2) ^ 2 ≤ C ^ 2 := by
          nlinarith [sq_abs (H.valueAtTime p.1 p.2),
            abs_nonneg (H.valueAtTime p.1 p.2)]
        have heq :
            (H.valueAtTime p.1 p.2 *
                (I.approximants n).toSimpleProcess.valueAtTime p.1 p.2 -
              H.valueAtTime p.1 p.2 * σ.process p.1 p.2) ^ 2 =
              (H.valueAtTime p.1 p.2) ^ 2 *
                ((I.approximants n).toSimpleProcess.valueAtTime p.1 p.2 -
                  σ.process p.1 p.2) ^ 2 := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hv_sq (sq_nonneg _)

end TextbookStochasticIntegral

/-- The left-point stochastic Riemann sum
`Σ H(tᵢ)(I_{tᵢ₊₁ ∧ t} - I_{tᵢ ∧ t})` on a uniform partition of `[0,T]`. -/
noncomputable def leftPointStochasticSum
    (integrator multiplier : ℝ → Ω → ℝ)
    (T : ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin (n + 1),
    multiplier (↑(i : ℕ) * T / ↑(n + 1)) ω *
      (integrator (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) t) ω -
       integrator (min (↑(i : ℕ) * T / ↑(n + 1)) t) ω)

/-- A real-valued Itô process on nonnegative time. -/
structure ItoProcess (F : Filtration Ω ℝ) (μ : Measure Ω) where
  process : ℝ → Ω → ℝ
  drift : DriftProcess F μ
  diffusion : ItoIntegrand F μ
  brownian : BrownianMotionOn F μ
  stochasticIntegral : StochasticIntegral F μ brownian diffusion
  decomposition : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ,
    process t ω = process 0 ω +
      (∫ s in Set.Icc 0 t, drift.process s ω ∂volume) +
      stochasticIntegral.process t ω
  progressive : MeasureTheory.ProgMeasurable F process
  jointly_measurable : Measurable (Function.uncurry process)

namespace ItoProcess

variable {F : Filtration Ω ℝ}

/-- Progressive measurability implies adaptedness of the state process. -/
theorem adapted (X : ItoProcess F μ) : MeasureTheory.StronglyAdapted F X.process :=
  X.progressive.stronglyAdapted

/-- Convert a textbook Itô process to the proof-oriented implementation
structure. The extra arguments are proof regularity assumptions required only
by that older structure; bounded diffusion supplies its everywhere pathwise
square-integrability field. -/
noncomputable def toModel [SFinite μ] (X : ItoProcess F μ)
    (hσ : ∃ C : ℝ, ∀ t ω, |X.diffusion.process t ω| ≤ C)
    (hcontinuous : ∀ᵐ ω ∂μ, Continuous (fun t => X.process t ω))
    (husual : F.usualConditions μ) :
    ItoProcessModel F μ where
  process := X.process
  drift := X.drift.process
  diffusion := X.diffusion.process
  BM := X.brownian.toBrownianMotion
  stoch_integral := X.stochasticIntegral.process
  stoch_integral_is_L2_limit := by
    refine ⟨fun n => (X.stochasticIntegral.approximants n).toSimpleProcess,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n i
      exact X.stochasticIntegral.approximants n |>.toSimpleProcess_adapted i
    · intro n i
      exact X.stochasticIntegral.approximants n |>.toSimpleProcess_bounded i
    · intro n i
      exact X.stochasticIntegral.approximants n |>.toSimpleProcess_times_nonneg i
    · intro t ht
      simpa [ElementaryPredictableProcess.stochasticIntegral_at] using
        X.stochasticIntegral.integral_L2_tendsto t ht
    · intro t ht
      simpa [ElementaryPredictableProcess.stochasticIntegral_at] using
        X.stochasticIntegral.isometry_tendsto t ht
    · intro t ht
      simpa [ElementaryPredictableProcess.valueAtTime] using
        X.stochasticIntegral.integrand_L2_tendsto t ht
    · intro t ht
      simpa [ElementaryPredictableProcess.stochasticIntegral_at] using
        X.stochasticIntegral.ae_tendsto t ht
  integral_form := X.decomposition
  process_adapted := fun t => (X.adapted t).measurable
  drift_time_integrable := X.drift.locally_integrable
  drift_adapted := X.drift.adapted
  drift_jointly_measurable := X.drift.jointly_measurable
  diffusion_adapted := X.diffusion.adapted
  diffusion_jointly_measurable := X.diffusion.jointly_measurable
  diffusion_sq_time_integrable := by
    obtain ⟨C, hC⟩ := hσ
    intro ω t ht
    have hfinite : volume (Set.Icc (0 : ℝ) t) ≠ ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    exact (integrableOn_const hfinite :
      IntegrableOn (fun _ : ℝ => C ^ 2) (Set.Icc 0 t) volume).mono'
      ((X.diffusion.jointly_measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun s => by
        simp only [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC s ω) 2)
  diffusion_sq_integral_integrable := X.diffusion.squareIntegral_integrable
  F_le_BM_F := by
    intro t
    rw [X.brownian.filtration_eq]
  BM_adapted_to_F := X.brownian.adapted
  usual_conditions := husual
  process_continuous := hcontinuous

end ItoProcess

end SPDE
