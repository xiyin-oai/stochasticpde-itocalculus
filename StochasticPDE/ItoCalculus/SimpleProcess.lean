/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.BrownianMotion

/-!
# Simple Processes and Their Stochastic Integrals

This file defines simple (step) processes, their stochastic integrals against
Brownian motion, the step-function value lookup `valueAtTime`, and proves the
martingale property of the time-parameterized stochastic integral.

## Main Definitions

* `SimpleProcess` — a simple (step) process on a finite partition
* `SimpleProcess.stochasticIntegral` — Σ Hᵢ ΔWᵢ (full integral)
* `SimpleProcess.stochasticIntegral_at` — time-parameterized integral
* `SimpleProcess.valueAtTime` — step function evaluation at a given time

## Main Results

* `stochasticIntegral_at_martingale` — the simple stochastic integral is a martingale
* `setIntegral_adapted_mul_increment_zero` — ∫_A g·ΔW = 0 for adapted g

## References

* Karatzas, Shreve, "Brownian Motion and Stochastic Calculus", Chapter 3
-/

namespace SPDE

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## Simple Process Definition -/

/-- A simple (step) process defined by a finite partition. -/
structure SimpleProcess (F : Filtration Ω ℝ) where
  n : ℕ
  times : Fin n → ℝ
  values : Fin n → Ω → ℝ
  increasing : ∀ i j : Fin n, i < j → times i < times j
  adapted : ∀ i : Fin n, Measurable (values i)

namespace SimpleProcess

variable {F : Filtration Ω ℝ}

/-! ## Stochastic Integrals -/

/-- The stochastic integral of a simple process w.r.t. Brownian motion:
    Σᵢ Hᵢ · (W_{t_{i+1}} - W_{t_i}) -/
noncomputable def stochasticIntegral (H : SimpleProcess F) (W : BrownianMotion Ω μ) : Ω → ℝ :=
  fun ω =>
    ∑ i : Fin H.n, if h : (i : ℕ) + 1 < H.n then
      H.values i ω * (W.process (H.times ⟨i + 1, h⟩) ω - W.process (H.times i) ω)
    else 0

/-- The time-parameterized stochastic integral.
    At time t, includes full summands for completed intervals and a partial
    summand for the interval containing t. -/
noncomputable def stochasticIntegral_at (H : SimpleProcess F) (W : BrownianMotion Ω μ)
    (t : ℝ) : Ω → ℝ :=
  fun ω =>
    ∑ i : Fin H.n, if h : (i : ℕ) + 1 < H.n then
      if H.times ⟨i + 1, h⟩ ≤ t then
        H.values i ω * (W.process (H.times ⟨i + 1, h⟩) ω - W.process (H.times i) ω)
      else if H.times i ≤ t then
        H.values i ω * (W.process t ω - W.process (H.times i) ω)
      else 0
    else 0

/-! ## Step Function Value Lookup -/

/-- The value of a simple process step function at time s.
    Returns `H.values j` if s ∈ [t_j, t_{j+1}), otherwise 0. -/
noncomputable def valueAtTime (H : SimpleProcess F) (s : ℝ) : Ω → ℝ :=
  if h : ∃ (j : Fin H.n) (_ : (j : ℕ) + 1 < H.n),
    H.times j ≤ s ∧ s < H.times ⟨(j : ℕ) + 1, ‹_›⟩
  then H.values h.choose
  else fun _ => 0

/-- valueAtTime is measurable (ambient σ-algebra). -/
theorem measurable_valueAtTime (H : SimpleProcess F) (s : ℝ) :
    Measurable (H.valueAtTime s) := by
  unfold valueAtTime
  split
  · exact H.adapted _
  · exact measurable_const

/-- valueAtTime is measurable at the filtration σ-algebra of its time argument. -/
theorem valueAtTime_measurable_filtration (H : SimpleProcess F)
    {W : BrownianMotion Ω μ} (s : ℝ)
    (hH : ∀ i : Fin H.n, @Measurable Ω ℝ (W.F.σ_algebra (H.times i)) _ (H.values i)) :
    @Measurable Ω ℝ (W.F.σ_algebra s) _ (H.valueAtTime s) := by
  unfold valueAtTime
  split
  · next h =>
    have hs_le := h.choose_spec.choose_spec.1
    exact (hH h.choose).mono (W.F.mono _ _ hs_le) le_rfl
  · exact measurable_const

/-- valueAtTime is bounded if all values are bounded. -/
theorem valueAtTime_bounded (H : SimpleProcess F) (s : ℝ)
    (hb : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C) :
    ∃ C : ℝ, ∀ ω, |H.valueAtTime s ω| ≤ C := by
  unfold valueAtTime
  split
  · next h => exact hb h.choose
  · exact ⟨0, fun ω => by simp⟩

/-- valueAtTime has a uniform bound over all times. -/
theorem valueAtTime_uniform_bounded (H : SimpleProcess F)
    (hb : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ω, |H.valueAtTime s ω| ≤ C := by
  by_cases hn : H.n = 0
  · exact ⟨0, le_refl _, fun s ω => by
      have : H.valueAtTime s ω = 0 := by
        unfold valueAtTime
        rw [dif_neg]; push_neg; intro j; exact absurd j.isLt (by omega)
      simp [this]⟩
  · choose Cs hCs using hb
    refine ⟨∑ i : Fin H.n, (|Cs i| + 1),
      Finset.sum_nonneg (fun i _ => by positivity), fun s ω => ?_⟩
    unfold valueAtTime
    split
    · next h =>
      have h1 : |H.values h.choose ω| ≤ |Cs h.choose| + 1 :=
        (hCs h.choose ω).trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))
      exact h1.trans (Finset.single_le_sum
        (f := fun i => |Cs i| + 1) (fun j _ => by positivity) (Finset.mem_univ _))
    · simp; exact Finset.sum_nonneg (fun i _ => by positivity)

/-! ## Martingale Property Infrastructure -/

/-- For A ∈ F_r, g F_r-measurable and bounded, 0 ≤ r ≤ u:
    ∫_A g·(W_u - W_r) dμ = 0.

    Fundamental building block for the martingale property. -/
theorem setIntegral_adapted_mul_increment_zero
    (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    {g : Ω → ℝ} {r u : ℝ}
    (hg_meas : @Measurable Ω ℝ (W.F.σ_algebra r) _ g)
    (hg_int : Integrable g μ)
    (hr : 0 ≤ r) (hru : r ≤ u)
    (A : Set Ω) (hA : @MeasurableSet Ω (W.F.σ_algebra r) A) :
    ∫ ω in A, g ω * (W.toAdapted.process u ω - W.toAdapted.process r ω) ∂μ = 0 :=
  Probability.setIntegral_mul_zero_of_adapted_and_indep_zero_mean
    (W.F.le_ambient r) hg_meas hA hg_int.integrableOn
    (W.increment_integrable r u hr hru)
    (W.independent_increments r u hr hru)
    (W.increment_mean_zero r u hr hru)

/-- A bounded adapted process value is integrable on a probability space. -/
theorem values_integrable (H : SimpleProcess F) (W : BrownianMotion Ω μ)
    [IsProbabilityMeasure μ]
    (hH_adapted_all : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.F.σ_algebra (H.times i)) _ (H.values i))
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (i : Fin H.n) :
    Integrable (H.values i) μ := by
  obtain ⟨Ci, hCi⟩ := hH_bdd i
  exact Integrable.of_bound
    ((hH_adapted_all i).mono (W.F.le_ambient _) le_rfl).aestronglyMeasurable
    Ci
    (ae_of_all μ (fun ω => by simp only [Real.norm_eq_abs]; exact hCi ω))

/-- H_i * (W_v - W_u) is integrable on any set. -/
private theorem integrableOn_values_mul_increment
    (H : SimpleProcess F) (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (hH_adapted_all : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.F.σ_algebra (H.times i)) _ (H.values i))
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (i : Fin H.n) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (A : Set Ω) :
    IntegrableOn (fun ω => H.values i ω *
      (W.toAdapted.process v ω - W.toAdapted.process u ω)) A μ := by
  apply Integrable.integrableOn
  obtain ⟨Ci, hCi⟩ := hH_bdd i
  exact Integrable.bdd_mul (c := Ci) (W.increment_integrable u v hu huv)
    ((hH_adapted_all i).mono (W.F.le_ambient _) le_rfl).aestronglyMeasurable
    (ae_of_all μ (fun ω => by simp only [Real.norm_eq_abs]; exact hCi ω))

/-- Individual future summand has zero set integral.
    For j ≤ i and A ∈ F_{t_j}: ∫_A Hᵢ·ΔWᵢ dμ = 0. -/
theorem setIntegral_summand_zero_of_future
    (H : SimpleProcess F) (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (hH_adapted_all : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.F.σ_algebra (H.times i)) _ (H.values i))
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_times_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (j i : Fin H.n) (hi : (i : ℕ) + 1 < H.n)
    (hij : (j : ℕ) ≤ (i : ℕ))
    (A : Set Ω) (hA : @MeasurableSet Ω (W.F.σ_algebra (H.times j)) A) :
    ∫ ω in A, H.values i ω *
      (W.toAdapted.process (H.times ⟨i + 1, hi⟩) ω -
       W.toAdapted.process (H.times i) ω) ∂μ = 0 := by
  have hA_i : @MeasurableSet Ω (W.F.σ_algebra (H.times i)) A := by
    rcases Nat.eq_or_lt_of_le hij with h_eq | hlt
    · have hji : j = i := Fin.ext h_eq
      rw [← hji]; exact hA
    · exact (W.F.mono _ _ (le_of_lt (H.increasing j i (Fin.lt_def.mpr hlt)))) A hA
  exact setIntegral_adapted_mul_increment_zero W (hH_adapted_all i)
    (values_integrable H W hH_adapted_all hH_bdd i)
    (hH_times_nn i)
    (le_of_lt (H.increasing i ⟨(i : ℕ) + 1, hi⟩ (by simp [Fin.lt_def])))
    A hA_i

/-! ## The Martingale Property -/

/-- The time-parameterized simple stochastic integral is a martingale:
    for 0 ≤ s ≤ t and A ∈ F_s,
    ∫_A stochasticIntegral_at(H, W, t) dμ = ∫_A stochasticIntegral_at(H, W, s) dμ. -/
theorem stochasticIntegral_at_martingale
    (H : SimpleProcess F) (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (hH_adapted_all : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.F.σ_algebra (H.times i)) _ (H.values i))
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_times_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (A : Set Ω) (hA : @MeasurableSet Ω (W.F.σ_algebra s) A) :
    ∫ ω in A, H.stochasticIntegral_at W t ω ∂μ =
    ∫ ω in A, H.stochasticIntegral_at W s ω ∂μ := by
  simp only [stochasticIntegral_at, BrownianMotion.process]
  set f : Fin H.n → ℝ → Ω → ℝ := fun i τ ω =>
    if h : (i : ℕ) + 1 < H.n then
      if H.times ⟨i + 1, h⟩ ≤ τ then
        H.values i ω * (W.toAdapted.process (H.times ⟨i + 1, h⟩) ω -
          W.toAdapted.process (H.times i) ω)
      else if H.times i ≤ τ then
        H.values i ω * (W.toAdapted.process τ ω - W.toAdapted.process (H.times i) ω)
      else 0
    else 0 with hf_def
  have hf_int : ∀ i τ, 0 ≤ τ → IntegrableOn (f i τ) A μ := by
    intro i τ hτ
    simp only [hf_def]
    split_ifs with h h1 h2
    · exact integrableOn_values_mul_increment H W hH_adapted_all hH_bdd i _ _
        (hH_times_nn i)
        (le_of_lt (H.increasing i ⟨(i : ℕ) + 1, h⟩ (by simp [Fin.lt_def]))) A
    · exact integrableOn_values_mul_increment H W hH_adapted_all hH_bdd i _ _
        (hH_times_nn i) h2 A
    · exact integrableOn_zero
    · exact integrableOn_zero
  suffices h_summand : ∀ i : Fin H.n,
      ∫ ω in A, f i t ω ∂μ = ∫ ω in A, f i s ω ∂μ by
    have hint_t : ∀ i : Fin H.n, IntegrableOn (f i t) A μ := fun i => hf_int i t (le_trans hs hst)
    have hint_s : ∀ i : Fin H.n, IntegrableOn (f i s) A μ := fun i => hf_int i s hs
    rw [show (fun ω => ∑ i : Fin H.n, f i t ω) = (fun ω => ∑ i, f i t ω) from rfl,
        show (fun ω => ∑ i : Fin H.n, f i s ω) = (fun ω => ∑ i, f i s ω) from rfl]
    simp_rw [integral_finset_sum _ (fun i _ => hint_t i),
             integral_finset_sum _ (fun i _ => hint_s i)]
    exact Finset.sum_congr rfl (fun i _ => h_summand i)
  intro i
  simp only [hf_def]
  by_cases hi : (i : ℕ) + 1 < H.n
  · simp only [dif_pos hi]
    by_cases h_full_s : H.times ⟨(i : ℕ) + 1, hi⟩ ≤ s
    · simp only [if_pos h_full_s, if_pos (le_trans h_full_s hst)]
    · push_neg at h_full_s
      by_cases h_start_s : H.times i ≤ s
      · simp only [if_neg (not_le.mpr h_full_s), if_pos h_start_s]
        by_cases h_full_t : H.times ⟨(i : ℕ) + 1, hi⟩ ≤ t
        · simp only [if_pos h_full_t]
          suffices hdiff : ∫ ω in A, H.values i ω *
              (W.toAdapted.process (H.times ⟨(i : ℕ) + 1, hi⟩) ω -
               W.toAdapted.process (H.times i) ω) ∂μ -
              ∫ ω in A, H.values i ω *
              (W.toAdapted.process s ω - W.toAdapted.process (H.times i) ω) ∂μ = 0 by
            linarith
          rw [← integral_sub
            (integrableOn_values_mul_increment H W hH_adapted_all hH_bdd i _ _
              (hH_times_nn i)
              (le_of_lt (H.increasing i ⟨(i : ℕ) + 1, hi⟩ (by simp [Fin.lt_def]))) A)
            (integrableOn_values_mul_increment H W hH_adapted_all hH_bdd i _ _
              (hH_times_nn i) h_start_s A)]
          simp_rw [show ∀ ω, H.values i ω *
              (W.toAdapted.process (H.times ⟨(i : ℕ) + 1, hi⟩) ω -
               W.toAdapted.process (H.times i) ω) -
              H.values i ω *
              (W.toAdapted.process s ω - W.toAdapted.process (H.times i) ω) =
              H.values i ω *
              (W.toAdapted.process (H.times ⟨(i : ℕ) + 1, hi⟩) ω -
               W.toAdapted.process s ω)
            from fun ω => by ring]
          have hHi_s_meas : @Measurable Ω ℝ (W.F.σ_algebra s) _ (H.values i) :=
            (hH_adapted_all i).mono (W.F.mono _ _ h_start_s) le_rfl
          exact setIntegral_adapted_mul_increment_zero W hHi_s_meas
            (values_integrable H W hH_adapted_all hH_bdd i)
            hs (le_of_lt h_full_s) A hA
        · push_neg at h_full_t
          have h_start_t : H.times i ≤ t := le_trans h_start_s hst
          simp only [if_neg (not_le.mpr h_full_t), if_pos h_start_t]
          suffices hdiff : ∫ ω in A, H.values i ω *
              (W.toAdapted.process t ω - W.toAdapted.process (H.times i) ω) ∂μ -
              ∫ ω in A, H.values i ω *
              (W.toAdapted.process s ω - W.toAdapted.process (H.times i) ω) ∂μ = 0 by
            linarith
          rw [← integral_sub
            (integrableOn_values_mul_increment H W hH_adapted_all hH_bdd i _ _
              (hH_times_nn i) h_start_t A)
            (integrableOn_values_mul_increment H W hH_adapted_all hH_bdd i _ _
              (hH_times_nn i) h_start_s A)]
          simp_rw [show ∀ ω, H.values i ω *
              (W.toAdapted.process t ω - W.toAdapted.process (H.times i) ω) -
              H.values i ω *
              (W.toAdapted.process s ω - W.toAdapted.process (H.times i) ω) =
              H.values i ω * (W.toAdapted.process t ω - W.toAdapted.process s ω)
            from fun ω => by ring]
          have hHi_s_meas : @Measurable Ω ℝ (W.F.σ_algebra s) _ (H.values i) :=
            (hH_adapted_all i).mono (W.F.mono _ _ h_start_s) le_rfl
          exact setIntegral_adapted_mul_increment_zero W hHi_s_meas
            (values_integrable H W hH_adapted_all hH_bdd i) hs hst A hA
      · push_neg at h_start_s
        simp only [if_neg (not_le.mpr h_full_s), if_neg (not_le.mpr h_start_s)]
        have hA_i : @MeasurableSet Ω (W.F.σ_algebra (H.times i)) A :=
          (W.F.mono _ _ (le_of_lt h_start_s)) A hA
        have hrhs_zero : ∫ ω in A, (0 : ℝ) ∂μ = 0 := by
          rw [setIntegral_const, smul_zero]
        by_cases h_full_t : H.times ⟨(i : ℕ) + 1, hi⟩ ≤ t
        · simp only [if_pos h_full_t]
          rw [hrhs_zero]
          exact setIntegral_adapted_mul_increment_zero W (hH_adapted_all i)
            (values_integrable H W hH_adapted_all hH_bdd i)
            (hH_times_nn i)
            (le_of_lt (H.increasing i ⟨(i : ℕ) + 1, hi⟩ (by simp [Fin.lt_def])))
            A hA_i
        · push_neg at h_full_t
          by_cases h_start_t : H.times i ≤ t
          · simp only [if_neg (not_le.mpr h_full_t), if_pos h_start_t]
            rw [hrhs_zero]
            exact setIntegral_adapted_mul_increment_zero W (hH_adapted_all i)
              (values_integrable H W hH_adapted_all hH_bdd i)
              (hH_times_nn i) h_start_t A hA_i
          · simp only [if_neg (not_le.mpr h_full_t), if_neg h_start_t]
  · simp [dif_neg hi]

end SimpleProcess

end SPDE
