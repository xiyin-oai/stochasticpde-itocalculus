/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.SimpleProcess
import StochasticPDE.ItoCalculus.L2LimitInfrastructure

/-!
# Itô Integral Properties

Proves that the Itô integral is a martingale by combining:
- Simple stochastic integrals are martingales (`stochasticIntegral_at_martingale`)
- L² limits preserve the martingale set-integral property

## Main Results

- `stochasticIntegral_at_integrable`: Simple SIs are integrable
- `stochasticIntegral_at_sub_sq_integrable`: SI - f ∈ L²
- `ito_integral_martingale_setIntegral`: L² limit inherits martingale property
-/

namespace SPDE

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace SimpleProcess

variable {F : Filtration Ω ℝ}

/-- A simple stochastic integral at time t is integrable when the process
    is bounded and adapted to the BM filtration, on a probability space. -/
theorem stochasticIntegral_at_integrable
    (H : SimpleProcess F) (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (hH_adapted_all : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.F.σ_algebra (H.times i)) _ (H.values i))
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_times_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (t : ℝ) (_ht : 0 ≤ t) :
    Integrable (H.stochasticIntegral_at W t) μ := by
  unfold stochasticIntegral_at
  simp only [BrownianMotion.process]
  apply integrable_finset_sum
  intro i _
  by_cases hi : (i : ℕ) + 1 < H.n
  · simp only [dif_pos hi]
    by_cases h_full : H.times ⟨(i : ℕ) + 1, hi⟩ ≤ t
    · simp only [if_pos h_full]
      obtain ⟨Ci, hCi⟩ := hH_bdd i
      exact Integrable.bdd_mul (c := Ci)
        (W.increment_integrable (H.times i) (H.times ⟨(i : ℕ) + 1, hi⟩)
          (hH_times_nn i)
          (le_of_lt (H.increasing i ⟨(i : ℕ) + 1, hi⟩ (by simp [Fin.lt_def]))))
        ((hH_adapted_all i).mono (W.F.le_ambient _) le_rfl).aestronglyMeasurable
        (ae_of_all μ (fun ω => by simp only [Real.norm_eq_abs]; exact hCi ω))
    · simp only [if_neg h_full]
      by_cases h_start : H.times i ≤ t
      · simp only [if_pos h_start]
        obtain ⟨Ci, hCi⟩ := hH_bdd i
        exact Integrable.bdd_mul (c := Ci)
          (W.increment_integrable (H.times i) t (hH_times_nn i) h_start)
          ((hH_adapted_all i).mono (W.F.le_ambient _) le_rfl).aestronglyMeasurable
          (ae_of_all μ (fun ω => by simp only [Real.norm_eq_abs]; exact hCi ω))
      · simp only [if_neg h_start]
        exact integrable_zero _ _ _
  · simp only [dif_neg hi]
    exact integrable_zero _ _ _

/-- Square-integrability of the difference between a simple integral and a limit function. -/
theorem stochasticIntegral_at_sub_sq_integrable
    (H : SimpleProcess F) (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (hH_adapted_all : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.F.σ_algebra (H.times i)) _ (H.values i))
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_times_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (f : Ω → ℝ) (hf_int : Integrable f μ)
    (hf_sq_int : Integrable (fun ω => (f ω)^2) μ)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => (H.stochasticIntegral_at W t ω - f ω) ^ 2) μ := by
  have hS_int := stochasticIntegral_at_integrable H W hH_adapted_all hH_bdd hH_times_nn t ht
  have hSf_asm : AEStronglyMeasurable (fun ω => H.stochasticIntegral_at W t ω - f ω) μ :=
    hS_int.aestronglyMeasurable.sub hf_int.aestronglyMeasurable
  rw [← memLp_two_iff_integrable_sq hSf_asm]
  have hf_memLp : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq hf_int.aestronglyMeasurable).mpr hf_sq_int
  suffices hS_memLp : MemLp (H.stochasticIntegral_at W t) 2 μ from hS_memLp.sub hf_memLp
  unfold stochasticIntegral_at
  simp only [BrownianMotion.process]
  apply memLp_finset_sum
  intro i _
  have h_mul_memLp : ∀ (s₁ s₂ : ℝ), 0 ≤ s₁ → s₁ ≤ s₂ →
      MemLp (fun ω => H.values i ω *
        (W.toAdapted.process s₂ ω - W.toAdapted.process s₁ ω)) 2 μ := by
    intro s₁ s₂ hs₁ hs₁₂
    have h_asm : AEStronglyMeasurable (fun ω => H.values i ω *
        (W.toAdapted.process s₂ ω - W.toAdapted.process s₁ ω)) μ :=
      ((hH_adapted_all i).mono (W.F.le_ambient _) le_rfl).mul
        (((W.toAdapted.adapted s₂).mono (W.F.le_ambient _) le_rfl).sub
          ((W.toAdapted.adapted s₁).mono (W.F.le_ambient _) le_rfl))
        |>.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq h_asm]
    have hsq : (fun ω => (H.values i ω *
        (W.toAdapted.process s₂ ω - W.toAdapted.process s₁ ω)) ^ 2) =
      (fun ω => (H.values i ω) ^ 2 *
        (W.toAdapted.process s₂ ω - W.toAdapted.process s₁ ω) ^ 2) := by
      ext ω; ring
    rw [hsq]
    obtain ⟨C, hC⟩ := hH_bdd i
    exact Integrable.bdd_mul (c := C ^ 2)
      (W.increment_sq_integrable s₁ s₂ hs₁ hs₁₂)
      (((hH_adapted_all i).mono (W.F.le_ambient _) le_rfl).pow_const 2).aestronglyMeasurable
      (ae_of_all μ (fun ω => by
        simp only [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2))
  by_cases hi : (i : ℕ) + 1 < H.n
  · simp only [dif_pos hi]
    by_cases h_full : H.times ⟨(i : ℕ) + 1, hi⟩ ≤ t
    · simp only [if_pos h_full]
      exact h_mul_memLp (H.times i) (H.times ⟨(i : ℕ) + 1, hi⟩)
        (hH_times_nn i)
        (le_of_lt (H.increasing i ⟨(i : ℕ) + 1, hi⟩ (by simp [Fin.lt_def])))
    · simp only [if_neg h_full]
      by_cases h_start : H.times i ≤ t
      · simp only [if_pos h_start]
        exact h_mul_memLp (H.times i) t (hH_times_nn i) h_start
      · simp only [if_neg h_start]
        exact memLp_const (0 : ℝ)
  · simp only [dif_neg hi]
    exact memLp_const (0 : ℝ)

end SimpleProcess

/-- The Itô integral satisfies the martingale set-integral property:
    for 0 ≤ s ≤ t ≤ T and A ∈ F_s, ∫_A I(t) dμ = ∫_A I(s) dμ.

    Combines simple process martingale property with L² limit infrastructure. -/
theorem ito_integral_martingale_setIntegral
    {F : Filtration Ω ℝ} {T : ℝ}
    (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (integral : ℝ → Ω → ℝ)
    (approx : ℕ → SimpleProcess F)
    (hH_adapted : ∀ n, ∀ i : Fin (approx n).n,
      @Measurable Ω ℝ (W.F.σ_algebra ((approx n).times i)) _ ((approx n).values i))
    (hH_bdd : ∀ n, ∀ i : Fin (approx n).n,
      ∃ C : ℝ, ∀ ω, |(approx n).values i ω| ≤ C)
    (hH_times_nn : ∀ n, ∀ i : Fin (approx n).n, 0 ≤ (approx n).times i)
    (hL2 : ∀ t : ℝ, 0 ≤ t → t ≤ T →
      Filter.Tendsto (fun n => ∫ ω, (SimpleProcess.stochasticIntegral_at (approx n) W t ω -
                                       integral t ω)^2 ∂μ)
        Filter.atTop (nhds 0))
    (hI_int : ∀ t, 0 ≤ t → t ≤ T → Integrable (integral t) μ)
    (hI_sq_int : ∀ t, 0 ≤ t → t ≤ T → Integrable (fun ω => (integral t ω) ^ 2) μ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {A : Set Ω} (hA : MeasurableSet[W.F.σ_algebra s] A) :
    ∫ ω in A, integral t ω ∂μ = ∫ ω in A, integral s ω ∂μ := by
  exact martingale_setIntegral_eq_of_L2_limit
    (hI_int s hs (le_trans hst ht))
    (hI_int t (le_trans hs hst) ht)
    (fun n => SimpleProcess.stochasticIntegral_at_integrable (approx n) W
      (hH_adapted n) (hH_bdd n) (hH_times_nn n) s hs)
    (fun n => SimpleProcess.stochasticIntegral_at_integrable (approx n) W
      (hH_adapted n) (hH_bdd n) (hH_times_nn n) t (le_trans hs hst))
    (fun n => SimpleProcess.stochasticIntegral_at_sub_sq_integrable (approx n) W
      (hH_adapted n) (hH_bdd n) (hH_times_nn n)
      (integral s) (hI_int s hs (le_trans hst ht))
      (hI_sq_int s hs (le_trans hst ht)) s hs)
    (fun n => SimpleProcess.stochasticIntegral_at_sub_sq_integrable (approx n) W
      (hH_adapted n) (hH_bdd n) (hH_times_nn n)
      (integral t) (hI_int t (le_trans hs hst) ht)
      (hI_sq_int t (le_trans hs hst) ht) t (le_trans hs hst))
    (hL2 s hs (le_trans hst ht))
    (hL2 t (le_trans hs hst) ht)
    (W.F.le_ambient s A hA)
    (fun n => SimpleProcess.stochasticIntegral_at_martingale (approx n) W
      (hH_adapted n) (hH_bdd n) (hH_times_nn n) s t hs hst A hA)

end SPDE
