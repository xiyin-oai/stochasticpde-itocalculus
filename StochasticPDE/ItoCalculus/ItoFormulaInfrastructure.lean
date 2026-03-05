/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.BrownianMotion
import StochasticPDE.ItoCalculus.Probability
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Itô Formula Infrastructure

Analytical estimates for the Itô formula proof: Gaussian moments,
BM quadratic variation L² convergence, and weighted QV bounds.

## Main Results

- `fourth_moment_gaussianReal`: ∫ x⁴ d(gaussianReal 0 v) = 3v²
- `IsGaussian.fourth_moment`: E[X⁴] = 3σ⁴ for X ~ N(0, σ²)
- `BrownianMotion.increment_fourth_moment`: E[(ΔW)⁴] = 3(Δt)²
- `BrownianMotion.increment_sq_minus_dt_variance`: E[((ΔW)²-Δt)²] = 2(Δt)²
- `bm_qv_L2_convergence`: QV sum → T in L²
- `weighted_qv_sum_L2_bound`: E[(Σ gᵢ·((ΔWᵢ)²-Δt))²] ≤ C²·2T²/n
- `weighted_qv_L2_convergence`: weighted QV sum → 0 in L²
-/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped NNReal

noncomputable section

namespace SPDE

/-! ## Derivative computations for exp(v·t²/2) -/

variable (v : ℝ)

private lemma hasDerivAt_gauss_exp (t : ℝ) :
    HasDerivAt (fun t => rexp (v * t ^ 2 / 2)) (v * t * rexp (v * t ^ 2 / 2)) t := by
  have hg : HasDerivAt (fun t => v * t ^ 2 / 2) (v * t) t := by
    have h := (hasDerivAt_pow 2 t).const_mul v |>.div_const 2
    convert h using 1; ring
  convert hg.exp using 1; ring

private lemma hasDerivAt_poly_mul_gauss (p : ℝ → ℝ) (p'_val : ℝ) (t : ℝ)
    (hp : HasDerivAt p p'_val t) :
    HasDerivAt (fun t => p t * rexp (v * t ^ 2 / 2))
      ((p'_val + v * t * p t) * rexp (v * t ^ 2 / 2)) t := by
  have hexp := hasDerivAt_gauss_exp v t
  convert hp.mul hexp using 1; ring

private lemma deriv_f0 :
    deriv (fun t => rexp (v * t ^ 2 / 2)) =
      fun t => v * t * rexp (v * t ^ 2 / 2) := by
  ext t; exact (hasDerivAt_gauss_exp v t).deriv

private lemma deriv_f1 (t : ℝ) :
    deriv (fun t => v * t * rexp (v * t ^ 2 / 2)) t =
      (v + v ^ 2 * t ^ 2) * rexp (v * t ^ 2 / 2) := by
  have hp : HasDerivAt (fun t => v * t) v t := by
    simpa [Function.id_def, mul_one] using (hasDerivAt_id t).const_mul v
  have := (hasDerivAt_poly_mul_gauss v (fun t => v * t) v t hp).deriv
  convert this using 1; ring

private lemma deriv_f2 (t : ℝ) :
    deriv (fun t => (v + v ^ 2 * t ^ 2) * rexp (v * t ^ 2 / 2)) t =
      (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * rexp (v * t ^ 2 / 2) := by
  have hp : HasDerivAt (fun t => v + v ^ 2 * t ^ 2) (2 * v ^ 2 * t) t := by
    have h1 := (hasDerivAt_pow 2 t).const_mul (v ^ 2)
    have h2 := (hasDerivAt_const t v).add h1
    convert h2 using 1; ring
  have := (hasDerivAt_poly_mul_gauss v (fun t => v + v ^ 2 * t ^ 2) (2 * v ^ 2 * t) t hp).deriv
  convert this using 1; ring

private lemma deriv_f3 (t : ℝ) :
    deriv (fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * rexp (v * t ^ 2 / 2)) t =
      (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * rexp (v * t ^ 2 / 2) := by
  have hp : HasDerivAt (fun t => 3 * v ^ 2 * t + v ^ 3 * t ^ 3)
      (3 * v ^ 2 + 3 * v ^ 3 * t ^ 2) t := by
    have h1 := (hasDerivAt_id t).const_mul (3 * v ^ 2)
    have h2 := (hasDerivAt_pow 3 t).const_mul (v ^ 3)
    convert h1.add h2 using 1; ring
  have := (hasDerivAt_poly_mul_gauss v (fun t => 3 * v ^ 2 * t + v ^ 3 * t ^ 3)
    (3 * v ^ 2 + 3 * v ^ 3 * t ^ 2) t hp).deriv
  convert this using 1; ring

private lemma fourth_deriv_gauss_at_zero :
    deriv (fun t => deriv (fun t => deriv (fun t => deriv
      (fun t => rexp (v * t ^ 2 / 2)) t) t) t) 0 = 3 * v ^ 2 := by
  conv_lhs =>
    arg 1; ext t; arg 1; ext t; arg 1; ext t
    rw [(hasDerivAt_gauss_exp v t).deriv]
  conv_lhs =>
    arg 1; ext t; arg 1; ext t
    rw [deriv_f1 v t]
  conv_lhs =>
    arg 1; ext t
    rw [deriv_f2 v t]
  rw [deriv_f3 v 0]
  simp [exp_zero]

private lemma third_deriv_gauss_at_zero :
    deriv (fun t => deriv (fun t => deriv
      (fun t => rexp (v * t ^ 2 / 2)) t) t) 0 = 0 := by
  conv_lhs =>
    arg 1; ext t; arg 1; ext t
    rw [(hasDerivAt_gauss_exp v t).deriv]
  conv_lhs =>
    arg 1; ext t
    rw [deriv_f1 v t]
  rw [deriv_f2 v 0]
  simp [exp_zero]

/-! ## Gaussian Third and Fourth Moments -/

theorem third_moment_gaussianReal (μ_val : ℝ) (v : ℝ≥0) :
    ∫ x, (x - μ_val) ^ 3 ∂gaussianReal μ_val v = 0 := by
  calc ∫ x, (x - μ_val) ^ 3 ∂gaussianReal μ_val v
  _ = ∫ x, x ^ 3 ∂(gaussianReal μ_val v).map (fun x => x - μ_val) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  _ = ∫ x, x ^ 3 ∂gaussianReal 0 v := by
    simp [gaussianReal_map_sub_const]
  _ = iteratedDeriv 3 (mgf (fun x => x) (gaussianReal 0 v)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  _ = 0 := by
    rw [mgf_fun_id_gaussianReal]
    simp only [zero_mul, zero_add]
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact third_deriv_gauss_at_zero ↑v

theorem fourth_moment_gaussianReal (μ_val : ℝ) (v : ℝ≥0) :
    ∫ x, (x - μ_val) ^ 4 ∂gaussianReal μ_val v = 3 * (↑v : ℝ) ^ 2 := by
  calc ∫ x, (x - μ_val) ^ 4 ∂gaussianReal μ_val v
  _ = ∫ x, x ^ 4 ∂(gaussianReal μ_val v).map (fun x => x - μ_val) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  _ = ∫ x, x ^ 4 ∂gaussianReal 0 v := by
    simp [gaussianReal_map_sub_const]
  _ = iteratedDeriv 4 (mgf (fun x => x) (gaussianReal 0 v)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  _ = 3 * ↑v ^ 2 := by
    rw [mgf_fun_id_gaussianReal]
    simp only [zero_mul, zero_add]
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact fourth_deriv_gauss_at_zero ↑v

variable {Ω : Type*} [MeasurableSpace Ω]

theorem Probability.IsGaussian.third_moment {X : Ω → ℝ} {μ : Measure Ω} {variance : ℝ}
    (h : IsGaussian X μ 0 variance) :
    ∫ ω, (X ω) ^ 3 ∂μ = 0 := by
  have hX_am : AEMeasurable X μ := h.integrable.aemeasurable
  have hmap := h.map_eq_gaussianReal
  have htransfer : ∫ ω, (X ω) ^ 3 ∂μ = ∫ x, x ^ 3 ∂(μ.map X) :=
    (integral_map hX_am (by fun_prop : AEStronglyMeasurable (fun x => x ^ 3) (μ.map X))).symm
  rw [htransfer, hmap]
  have h0 := third_moment_gaussianReal 0 ⟨variance, h.variance_nonneg⟩
  simpa [sub_zero] using h0

theorem Probability.IsGaussian.fourth_moment {X : Ω → ℝ} {μ : Measure Ω} {variance : ℝ}
    (h : IsGaussian X μ 0 variance) :
    ∫ ω, (X ω) ^ 4 ∂μ = 3 * variance ^ 2 := by
  have hX_am : AEMeasurable X μ := h.integrable.aemeasurable
  have hmap := h.map_eq_gaussianReal
  have htransfer : ∫ ω, (X ω) ^ 4 ∂μ = ∫ x, x ^ 4 ∂(μ.map X) :=
    (integral_map hX_am (by fun_prop : AEStronglyMeasurable (fun x => x ^ 4) (μ.map X))).symm
  rw [htransfer, hmap]
  have h0 := fourth_moment_gaussianReal 0 ⟨variance, h.variance_nonneg⟩
  simpa [sub_zero] using h0

/-! ## BM Increment Moments -/

variable {μ : Measure Ω}

theorem BrownianMotion.increment_third_moment (W : BrownianMotion Ω μ) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, (W.toAdapted.process t ω - W.toAdapted.process s ω) ^ 3 ∂μ = 0 :=
  (W.gaussian_increments s t hs hst).third_moment

theorem BrownianMotion.increment_fourth_moment (W : BrownianMotion Ω μ) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, (W.toAdapted.process t ω - W.toAdapted.process s ω) ^ 4 ∂μ =
      3 * (t - s) ^ 2 :=
  (W.gaussian_increments s t hs hst).fourth_moment

/-- E[((ΔW)² - Δt)²] = 2(Δt)². Key estimate for QV L² convergence. -/
theorem BrownianMotion.increment_sq_minus_dt_variance (W : BrownianMotion Ω μ) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, ((W.toAdapted.process t ω - W.toAdapted.process s ω) ^ 2 - (t - s)) ^ 2 ∂μ =
      2 * (t - s) ^ 2 := by
  haveI : IsProbabilityMeasure μ := (W.gaussian_increments s t hs hst).isProbabilityMeasure
  have hX4 := W.increment_fourth_moment s t hs hst
  have hX2 := W.increment_variance s t hs hst
  have hX4_int := W.increment_all_moments s t hs hst 4
  have hX2_int := W.increment_sq_integrable s t hs hst
  have hexp : ∀ ω, ((W.toAdapted.process t ω - W.toAdapted.process s ω) ^ 2 -
      (t - s)) ^ 2 =
    (W.toAdapted.process t ω - W.toAdapted.process s ω) ^ 4 +
    ((-2 * (t - s)) * (W.toAdapted.process t ω - W.toAdapted.process s ω) ^ 2 +
    (t - s) ^ 2) := fun ω => by ring
  simp_rw [hexp]
  have hint_bc : Integrable (fun ω =>
      (-2 * (t - s)) * (W.toAdapted.process t ω - W.toAdapted.process s ω) ^ 2 +
      (t - s) ^ 2) μ :=
    (hX2_int.const_mul _).add (integrable_const _)
  have hint_b : Integrable (fun ω =>
      (-2 * (t - s)) * (W.toAdapted.process t ω - W.toAdapted.process s ω) ^ 2) μ :=
    hX2_int.const_mul _
  rw [integral_add hX4_int hint_bc]
  rw [integral_add hint_b (integrable_const _)]
  rw [integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  rw [hX4, hX2]; ring

/-! ## BM Quadratic Variation L² Convergence -/

/-- Sum of squared BM increments on uniform partition of [0, T] with n subintervals. -/
def bmQVSum (W : BrownianMotion Ω μ) (T : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n,
    (W.toAdapted.process ((↑i + 1) * T / ↑n) ω -
     W.toAdapted.process (↑i * T / ↑n) ω) ^ 2

/-- E[|QV_n - T|²] ≤ 2T²/n for uniform partitions. -/
theorem bm_qv_sum_L2_bound (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (hn : 0 < n) :
    ∫ ω, (bmQVSum W T n ω - T) ^ 2 ∂μ ≤ 2 * T ^ 2 / ↑n := by
  have hn_pos : (0 : ℝ) < ↑n := Nat.cast_pos.mpr hn
  have hn_ne : (↑n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let incr : Fin n → Ω → ℝ := fun i ω =>
    W.toAdapted.process ((↑(i : ℕ) + 1) * T / ↑n) ω -
    W.toAdapted.process (↑(i : ℕ) * T / ↑n) ω
  let Y : Fin n → Ω → ℝ := fun i ω => (incr i ω) ^ 2 - T / ↑n
  have hpt_nonneg : ∀ i : Fin n, 0 ≤ (↑(i : ℕ) : ℝ) * T / ↑n := fun i => by positivity
  have hpt_mono : ∀ i : Fin n,
      (↑(i : ℕ) : ℝ) * T / ↑n ≤ (↑(i : ℕ) + 1) * T / ↑n := by
    intro i; apply div_le_div_of_nonneg_right _ hn_pos.le; nlinarith
  have hrewrite : ∀ ω, bmQVSum W T n ω - T = ∑ i : Fin n, Y i ω := by
    intro ω
    have h1 : bmQVSum W T n ω = ∑ i : Fin n, (incr i ω) ^ 2 := by
      unfold bmQVSum; exact (Fin.sum_univ_eq_sum_range _ n).symm
    have h2 : T = ∑ _i : Fin n, (T / (↑n : ℝ)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
    rw [h1, h2, ← Finset.sum_sub_distrib]
  simp_rw [hrewrite]
  have hY_int : ∀ i : Fin n, Integrable (Y i) μ := fun i =>
    (W.increment_sq_integrable _ _ (hpt_nonneg i) (hpt_mono i)).sub (integrable_const _)
  have hindep_incr : ∀ i j : Fin n, i.val < j.val →
      IndepFun (incr i) (incr j) μ := by
    intro i j hij
    have hdisjoint : (↑(i : ℕ) + 1) * T / ↑n ≤ ↑(j : ℕ) * T / ↑n := by
      apply div_le_div_of_nonneg_right _ hn_pos.le
      have : (↑(i : ℕ) + 1 : ℝ) ≤ ↑(j : ℕ) := by exact_mod_cast hij
      nlinarith [hT]
    exact W.disjoint_independent _ _ _ _
      (hpt_nonneg i) (hpt_mono i) hdisjoint (hpt_mono j)
  have hφ : Measurable (fun x : ℝ => x ^ 2 - T / ↑n) :=
    (measurable_id.pow_const 2).sub measurable_const
  have hindep_Y : ∀ i j : Fin n, i ≠ j → IndepFun (Y i) (Y j) μ := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hindep_incr i j h).comp hφ hφ
    · exact ((hindep_incr j i h).comp hφ hφ).symm
  have hY_sq_int : ∀ i : Fin n, Integrable (fun ω => (Y i ω) ^ 2) μ := by
    intro i
    have hfun : ∀ ω, (Y i ω) ^ 2 =
        (incr i ω) ^ 4 + ((-2 * (T / ↑n)) * (incr i ω) ^ 2 + (T / ↑n) ^ 2) := by
      intro ω; ring
    simp_rw [hfun]
    exact (W.increment_all_moments _ _ (hpt_nonneg i) (hpt_mono i) 4).add
      ((W.increment_sq_integrable _ _ (hpt_nonneg i) (hpt_mono i)).const_mul _ |>.add
        (integrable_const _))
  have hcross_int : ∀ i j : Fin n, Integrable (fun ω => Y i ω * Y j ω) μ := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact (hY_sq_int i).congr (ae_of_all _ fun ω => by ring)
    · exact (hindep_Y i j hij).integrable_mul (hY_int i) (hY_int j)
  have hY_mean : ∀ j : Fin n, ∫ ω, Y j ω ∂μ = 0 := by
    intro j
    show ∫ ω, ((incr j ω) ^ 2 - T / ↑n) ∂μ = 0
    rw [integral_sub (W.increment_sq_integrable _ _ (hpt_nonneg j) (hpt_mono j))
        (integrable_const _)]
    rw [W.increment_variance _ _ (hpt_nonneg j) (hpt_mono j)]
    rw [integral_const]; simp only [probReal_univ, one_smul]
    show (↑(j : ℕ) + 1) * T / ↑n - ↑(j : ℕ) * T / ↑n - T / ↑n = 0
    field_simp; ring
  have horthog : ∀ i j : Fin n, i ≠ j → ∫ ω, Y i ω * Y j ω ∂μ = 0 := by
    intro i j hij
    have hind := (hindep_Y i j hij).integral_mul_eq_mul_integral
      (hY_int i).aestronglyMeasurable (hY_int j).aestronglyMeasurable
    change ∫ ω, (Y i * Y j) ω ∂μ = 0
    rw [hind, hY_mean j, mul_zero]
  have hpythag := SPDE.Probability.sum_sq_integral_eq_sum_integral_sq Y hcross_int horthog
  have hvar_each : ∀ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂μ = 2 * (T / ↑n) ^ 2 := by
    intro i
    have h := W.increment_sq_minus_dt_variance _ _ (hpt_nonneg i) (hpt_mono i)
    have hts : (↑(i : ℕ) + 1) * T / ↑n - ↑(i : ℕ) * T / ↑n = T / ↑n := by
      field_simp; ring
    simp_rw [hts] at h; exact h
  suffices heq : ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂μ = 2 * T ^ 2 / ↑n by linarith
  calc ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂μ
    _ = ∑ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂μ := hpythag
    _ = ∑ _i : Fin n, (2 * (T / ↑n) ^ 2) := by simp_rw [hvar_each]
    _ = ↑n * (2 * (T / ↑n) ^ 2) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = 2 * T ^ 2 / ↑n := by field_simp

/-- QV sum converges to T in L². -/
theorem bm_qv_L2_convergence (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => ∫ ω, (bmQVSum W T (n + 1) ω - T) ^ 2 ∂μ)
      atTop (nhds 0) := by
  apply squeeze_zero
  · intro n; positivity
  · intro n; exact bm_qv_sum_L2_bound W T hT (n + 1) (Nat.succ_pos n)
  · have h : (fun n : ℕ => 2 * T ^ 2 / (↑(n + 1) : ℝ)) =
        (fun n : ℕ => (2 * T ^ 2) * (1 / ((↑n : ℝ) + 1))) := by
      ext n; rw [Nat.cast_succ]; ring
    rw [h, show (0 : ℝ) = (2 * T ^ 2) * 0 from by ring]
    exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat

/-! ## Weighted BM Quadratic Variation -/

lemma comap_comp_le {Ω' : Type*} {f : Ω' → ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) :
    MeasurableSpace.comap (fun ω => φ (f ω)) inferInstance ≤
    MeasurableSpace.comap f inferInstance := by
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact ⟨φ ⁻¹' T, hφ hT, rfl⟩

private lemma indep_of_comp {m : MeasurableSpace Ω} {f : Ω → ℝ} {φ : ℝ → ℝ}
    (hφ : Measurable φ)
    (hindep : Indep m (MeasurableSpace.comap f inferInstance) μ) :
    Indep m (MeasurableSpace.comap (fun ω => φ (f ω)) inferInstance) μ :=
  ProbabilityTheory.indep_of_indep_of_le_right hindep (comap_comp_le hφ)

private lemma bm_adapted (W : BrownianMotion Ω μ) (t : ℝ) :
    @Measurable Ω ℝ (W.F.σ_algebra t) _ (W.toAdapted.process t) :=
  W.toAdapted.adapted t

/-- Weighted L² bound for BM quadratic variation sums.
    E[(Σ gᵢ · ((ΔWᵢ)² - T/n))²] ≤ C² · 2T²/n. -/
theorem weighted_qv_sum_L2_bound (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (hn : 0 < n)
    (g : Fin n → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg_adapted : ∀ i : Fin n,
      @Measurable Ω ℝ (W.F.σ_algebra (↑(i : ℕ) * T / ↑n)) _ (g i))
    (hg_bdd : ∀ i : Fin n, ∀ ω, |g i ω| ≤ C) :
    ∫ ω, (∑ i : Fin n, g i ω *
      ((W.toAdapted.process ((↑(i : ℕ) + 1) * T / ↑n) ω -
        W.toAdapted.process (↑(i : ℕ) * T / ↑n) ω) ^ 2 - T / ↑n))^2 ∂μ ≤
    C^2 * (2 * T^2 / ↑n) := by
  have hn_pos : (0 : ℝ) < ↑n := Nat.cast_pos.mpr hn
  have hn_ne : (↑n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let incr : Fin n → Ω → ℝ := fun i ω =>
    W.toAdapted.process ((↑(i : ℕ) + 1) * T / ↑n) ω -
    W.toAdapted.process (↑(i : ℕ) * T / ↑n) ω
  let Y : Fin n → Ω → ℝ := fun i ω => (incr i ω) ^ 2 - T / ↑n
  let a : Fin n → Ω → ℝ := fun i ω => g i ω * Y i ω
  have hpt_nonneg : ∀ i : Fin n, 0 ≤ (↑(i : ℕ) : ℝ) * T / ↑n := fun i => by positivity
  have hpt_mono : ∀ i : Fin n,
      (↑(i : ℕ) : ℝ) * T / ↑n ≤ (↑(i : ℕ) + 1) * T / ↑n := by
    intro i; apply div_le_div_of_nonneg_right _ hn_pos.le; nlinarith
  have hφ : Measurable (fun x : ℝ => x ^ 2 - T / ↑n) :=
    (measurable_id.pow_const 2).sub measurable_const
  have hg_meas_ambient : ∀ i : Fin n, Measurable (g i) :=
    fun i => (hg_adapted i).mono (W.F.le_ambient _) le_rfl
  have hY_int : ∀ i : Fin n, Integrable (Y i) μ := fun i =>
    (W.increment_sq_integrable _ _ (hpt_nonneg i) (hpt_mono i)).sub (integrable_const _)
  have ha_int : ∀ i : Fin n, Integrable (a i) μ := by
    intro i
    exact (hY_int i).bdd_mul (hg_meas_ambient i).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hg_bdd i ω)
  have hY_mean : ∀ j : Fin n, ∫ ω, Y j ω ∂μ = 0 := by
    intro j
    show ∫ ω, ((incr j ω) ^ 2 - T / ↑n) ∂μ = 0
    rw [integral_sub (W.increment_sq_integrable _ _ (hpt_nonneg j) (hpt_mono j))
        (integrable_const _)]
    rw [W.increment_variance _ _ (hpt_nonneg j) (hpt_mono j)]
    rw [integral_const]; simp only [probReal_univ, one_smul]
    show (↑(j : ℕ) + 1) * T / ↑n - ↑(j : ℕ) * T / ↑n - T / ↑n = 0
    field_simp; ring
  have hY_indep : ∀ i : Fin n,
      Indep (W.F.σ_algebra (↑(i : ℕ) * T / ↑n))
        (MeasurableSpace.comap (Y i) inferInstance) μ := by
    intro i
    exact indep_of_comp hφ (W.independent_increments _ _ (hpt_nonneg i) (hpt_mono i))
  have hY_adapted : ∀ i : Fin n,
      @Measurable Ω ℝ (W.F.σ_algebra ((↑(i : ℕ) + 1) * T / ↑n)) _ (Y i) := by
    intro i
    show @Measurable Ω ℝ (W.F.σ_algebra ((↑(i : ℕ) + 1) * T / ↑n)) _
      (fun ω => (incr i ω) ^ 2 - T / ↑n)
    apply Measurable.sub _ measurable_const
    apply Measurable.pow_const
    exact (bm_adapted W _).sub
      ((bm_adapted W _).mono (W.F.mono _ _ (hpt_mono i)) le_rfl)
  have horthog : ∀ i j : Fin n, i ≠ j → ∫ ω, a i ω * a j ω ∂μ = 0 := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    suffices key : ∀ i' j' : Fin n, i'.val < j'.val →
        ∫ ω, a i' ω * a j' ω ∂μ = 0 by
      rcases lt_or_gt_of_ne hne with h | h
      · exact key i j h
      · rw [show (fun ω => a i ω * a j ω) = (fun ω => a j ω * a i ω) from by ext ω; ring]
        exact key j i h
    intro i j h
    have hregroup : ∀ ω, a i ω * a j ω =
        (g i ω * Y i ω * g j ω) * Y j ω := by intro ω; ring
    simp_rw [hregroup]
    have hgi_at_j : @Measurable Ω ℝ (W.F.σ_algebra (↑(j : ℕ) * T / ↑n)) _ (g i) := by
      exact (hg_adapted i).mono (W.F.mono _ _ (by
        apply div_le_div_of_nonneg_right _ hn_pos.le
        have : (↑(i : ℕ) : ℝ) ≤ (↑(j : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt h
        nlinarith [hT])) le_rfl
    have hYi_at_j : @Measurable Ω ℝ (W.F.σ_algebra (↑(j : ℕ) * T / ↑n)) _ (Y i) := by
      exact (hY_adapted i).mono (W.F.mono _ _ (by
        apply div_le_div_of_nonneg_right _ hn_pos.le
        have : (↑(i : ℕ) : ℝ) + 1 ≤ (↑(j : ℕ) : ℝ) := by exact_mod_cast h
        nlinarith [hT])) le_rfl
    have hX_meas : @Measurable Ω ℝ (W.F.σ_algebra (↑(j : ℕ) * T / ↑n)) _
        (fun ω => g i ω * Y i ω * g j ω) := (hgi_at_j.mul hYi_at_j).mul (hg_adapted j)
    have hX_int : Integrable (fun ω => g i ω * Y i ω * g j ω) μ := by
      have : Integrable (fun ω => g j ω * (g i ω * Y i ω)) μ :=
        (ha_int i).bdd_mul (hg_meas_ambient j).aestronglyMeasurable
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hg_bdd j ω)
      exact this.congr (ae_of_all _ fun ω => by ring)
    exact SPDE.Probability.integral_mul_zero_of_indep_zero_mean
      (W.F.le_ambient _) hX_meas hX_int (hY_int j) (hY_indep j) (hY_mean j)
  have hY_sq_int : ∀ i : Fin n, Integrable (fun ω => (Y i ω) ^ 2) μ := by
    intro i
    have hfun : ∀ ω, (Y i ω) ^ 2 =
        (incr i ω) ^ 4 + ((-2 * (T / ↑n)) * (incr i ω) ^ 2 + (T / ↑n) ^ 2) := by
      intro ω; ring
    simp_rw [hfun]
    exact (W.increment_all_moments _ _ (hpt_nonneg i) (hpt_mono i) 4).add
      ((W.increment_sq_integrable _ _ (hpt_nonneg i) (hpt_mono i)).const_mul _ |>.add
        (integrable_const _))
  have hindep_incr : ∀ i j : Fin n, i.val < j.val →
      IndepFun (incr i) (incr j) μ := by
    intro i j hij
    have hdisjoint : (↑(i : ℕ) + 1) * T / ↑n ≤ ↑(j : ℕ) * T / ↑n := by
      apply div_le_div_of_nonneg_right _ hn_pos.le
      have : (↑(i : ℕ) + 1 : ℝ) ≤ ↑(j : ℕ) := by exact_mod_cast hij
      nlinarith [hT]
    exact W.disjoint_independent _ _ _ _
      (hpt_nonneg i) (hpt_mono i) hdisjoint (hpt_mono j)
  have hindep_Y_fun : ∀ i j : Fin n, i ≠ j → IndepFun (Y i) (Y j) μ := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hindep_incr i j h).comp hφ hφ
    · exact ((hindep_incr j i h).comp hφ hφ).symm
  have ha_sq_int : ∀ i : Fin n, Integrable (fun ω => (a i ω) ^ 2) μ := by
    intro i
    have hsq : ∀ ω, (a i ω) ^ 2 = (g i ω) ^ 2 * (Y i ω) ^ 2 := fun ω => by ring
    simp_rw [hsq]
    exact (hY_sq_int i).bdd_mul
      ((hg_meas_ambient i).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.mp (hg_bdd i ω)).1 (abs_le.mp (hg_bdd i ω)).2)
  have hcross_int : ∀ i j : Fin n, Integrable (fun ω => a i ω * a j ω) μ := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact (ha_sq_int i).congr (ae_of_all _ fun ω => by ring)
    · have hrewrite : (fun ω => a i ω * a j ω) =
          fun ω => (g i ω * g j ω) * (Y i ω * Y j ω) := by ext ω; ring
      rw [hrewrite]
      exact ((hindep_Y_fun i j hij).integrable_mul (hY_int i) (hY_int j)).bdd_mul
        ((hg_meas_ambient i).mul (hg_meas_ambient j)).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hg_bdd i ω) (hg_bdd j ω) (abs_nonneg _) hC)
  have hpythag := SPDE.Probability.sum_sq_integral_eq_sum_integral_sq a hcross_int horthog
  have hvar_bound : ∀ i : Fin n, ∫ ω, (a i ω) ^ 2 ∂μ ≤ C ^ 2 * (2 * (T / ↑n) ^ 2) := by
    intro i
    have hsq : ∀ ω, (a i ω) ^ 2 = (g i ω) ^ 2 * (Y i ω) ^ 2 := fun ω => by ring
    calc ∫ ω, (a i ω) ^ 2 ∂μ
        = ∫ ω, (g i ω) ^ 2 * (Y i ω) ^ 2 ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω => hsq ω)
      _ ≤ ∫ ω, C ^ 2 * (Y i ω) ^ 2 ∂μ := by
          apply integral_mono_of_nonneg
          · exact ae_of_all _ fun ω => mul_nonneg (sq_nonneg _) (sq_nonneg _)
          · exact (hY_sq_int i).const_mul _
          · exact ae_of_all _ fun ω => by
              exact mul_le_mul_of_nonneg_right
                (sq_le_sq' (abs_le.mp (hg_bdd i ω)).1 (abs_le.mp (hg_bdd i ω)).2) (sq_nonneg _)
      _ = C ^ 2 * ∫ ω, (Y i ω) ^ 2 ∂μ := integral_const_mul _ _
      _ = C ^ 2 * (2 * (T / ↑n) ^ 2) := by
          congr 1
          have h := W.increment_sq_minus_dt_variance _ _ (hpt_nonneg i) (hpt_mono i)
          have hts : (↑(i : ℕ) + 1) * T / ↑n - ↑(i : ℕ) * T / ↑n = T / ↑n := by
            field_simp; ring
          simp_rw [hts] at h; exact h
  suffices heq : ∫ ω, (∑ i : Fin n, a i ω) ^ 2 ∂μ ≤ C ^ 2 * (2 * T ^ 2 / ↑n) by
    exact heq
  calc ∫ ω, (∑ i : Fin n, a i ω) ^ 2 ∂μ
      = ∑ i : Fin n, ∫ ω, (a i ω) ^ 2 ∂μ := hpythag
    _ ≤ ∑ _i : Fin n, C ^ 2 * (2 * (T / ↑n) ^ 2) := Finset.sum_le_sum fun i _ => hvar_bound i
    _ = ↑n * (C ^ 2 * (2 * (T / ↑n) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = C ^ 2 * (2 * T ^ 2 / ↑n) := by field_simp

/-- The square of the weighted QV sum is integrable. -/
theorem weighted_qv_sq_integrable (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (hn : 0 < n)
    (g : Fin n → Ω → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hg_adapted : ∀ i : Fin n,
      @Measurable Ω ℝ (W.F.σ_algebra (↑(i : ℕ) * T / ↑n)) _ (g i))
    (hg_bdd : ∀ i : Fin n, ∀ ω, |g i ω| ≤ C) :
    Integrable (fun ω => (∑ i : Fin n, g i ω *
      ((W.toAdapted.process ((↑(i : ℕ) + 1) * T / ↑n) ω -
        W.toAdapted.process (↑(i : ℕ) * T / ↑n) ω) ^ 2 - T / ↑n))^2) μ := by
  have hn_pos : (0 : ℝ) < ↑n := Nat.cast_pos.mpr hn
  let incr : Fin n → Ω → ℝ := fun i ω =>
    W.toAdapted.process ((↑(i : ℕ) + 1) * T / ↑n) ω -
    W.toAdapted.process (↑(i : ℕ) * T / ↑n) ω
  let Y : Fin n → Ω → ℝ := fun i ω => (incr i ω) ^ 2 - T / ↑n
  let a : Fin n → Ω → ℝ := fun i ω => g i ω * Y i ω
  have hpt_nonneg : ∀ i : Fin n, 0 ≤ (↑(i : ℕ) : ℝ) * T / ↑n := fun i => by positivity
  have hpt_mono : ∀ i : Fin n,
      (↑(i : ℕ) : ℝ) * T / ↑n ≤ (↑(i : ℕ) + 1) * T / ↑n := by
    intro i; apply div_le_div_of_nonneg_right _ hn_pos.le; nlinarith
  have hg_meas_ambient : ∀ i : Fin n, Measurable (g i) :=
    fun i => (hg_adapted i).mono (W.F.le_ambient _) le_rfl
  have hY_sq_int : ∀ i : Fin n, Integrable (fun ω => (Y i ω) ^ 2) μ := by
    intro i
    have hfun : ∀ ω, (Y i ω) ^ 2 =
        (incr i ω) ^ 4 + ((-2 * (T / ↑n)) * (incr i ω) ^ 2 + (T / ↑n) ^ 2) := by
      intro ω; ring
    simp_rw [hfun]
    exact (W.increment_all_moments _ _ (hpt_nonneg i) (hpt_mono i) 4).add
      ((W.increment_sq_integrable _ _ (hpt_nonneg i) (hpt_mono i)).const_mul _ |>.add
        (integrable_const _))
  have ha_sq_int : ∀ i : Fin n, Integrable (fun ω => (a i ω) ^ 2) μ := by
    intro i
    have hsq : ∀ ω, (a i ω) ^ 2 = (g i ω) ^ 2 * (Y i ω) ^ 2 := fun ω => by ring
    simp_rw [hsq]
    exact (hY_sq_int i).bdd_mul
      ((hg_meas_ambient i).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.mp (hg_bdd i ω)).1 (abs_le.mp (hg_bdd i ω)).2)
  have hsum_sq_int : Integrable (fun ω => ∑ i : Fin n, (a i ω) ^ 2) μ :=
    integrable_finset_sum _ (fun i _ => ha_sq_int i)
  have hdom : ∀ ω, (∑ i : Fin n, a i ω) ^ 2 ≤ ↑n * ∑ i : Fin n, (a i ω) ^ 2 := by
    intro ω
    have h := @sq_sum_le_card_mul_sum_sq (Fin n) ℝ _ _ _ _ Finset.univ (fun i => a i ω)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hincr_meas : ∀ i : Fin n, Measurable (incr i) := fun i =>
    ((W.toAdapted.adapted _).mono (W.F.le_ambient _) le_rfl).sub
      ((W.toAdapted.adapted _).mono (W.F.le_ambient _) le_rfl)
  have ha_meas : ∀ i : Fin n, Measurable (a i) := fun i =>
    (hg_meas_ambient i).mul ((hincr_meas i).pow_const 2 |>.sub measurable_const)
  exact (hsum_sq_int.const_mul (↑n : ℝ)).mono'
    ((Finset.measurable_sum _ (fun i _ => ha_meas i)).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hdom ω)

/-- Weighted QV sum converges to 0 in L². -/
theorem weighted_qv_L2_convergence (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (T : ℝ) (hT : 0 ≤ T) (C : ℝ) (hC : 0 ≤ C)
    (g : ∀ n : ℕ, Fin (n + 1) → Ω → ℝ)
    (hg_adapted : ∀ n : ℕ, ∀ i : Fin (n + 1),
      @Measurable Ω ℝ (W.F.σ_algebra (↑(i : ℕ) * T / ↑(n + 1))) _ (g n i))
    (hg_bdd : ∀ n : ℕ, ∀ i : Fin (n + 1), ∀ ω, |g n i ω| ≤ C) :
    Tendsto (fun n => ∫ ω, (∑ i : Fin (n + 1), g n i ω *
      ((W.toAdapted.process ((↑(i : ℕ) + 1) * T / ↑(n + 1)) ω -
        W.toAdapted.process (↑(i : ℕ) * T / ↑(n + 1)) ω) ^ 2 -
        T / ↑(n + 1)))^2 ∂μ)
      atTop (nhds 0) := by
  apply squeeze_zero
  · intro n; positivity
  · intro n
    exact weighted_qv_sum_L2_bound W T hT (n + 1) (Nat.succ_pos n)
      (g n) C hC (hg_adapted n) (hg_bdd n)
  · have h : (fun n : ℕ => C ^ 2 * (2 * T ^ 2 / (↑(n + 1) : ℝ))) =
        (fun n : ℕ => (C ^ 2 * (2 * T ^ 2)) * (1 / ((↑n : ℝ) + 1))) := by
      ext n; rw [Nat.cast_succ]; ring
    rw [h, show (0 : ℝ) = (C ^ 2 * (2 * T ^ 2)) * 0 from by ring]
    exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat

end SPDE
