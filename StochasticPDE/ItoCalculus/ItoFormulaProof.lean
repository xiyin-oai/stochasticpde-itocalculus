/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.StochasticIntegration
import StochasticPDE.ItoCalculus.ItoFormulaInfrastructure
import StochasticPDE.ItoCalculus.ItoFormulaDecomposition
import StochasticPDE.ItoCalculus.ItoIntegralProperties
import StochasticPDE.ItoCalculus.QVConvergence
import StochasticPDE.ItoCalculus.WeightedQVBound
import StochasticPDE.ItoCalculus.RemainderIntegrability

/-!
# Itô Formula Analytic Infrastructure

## Strategy

The theorem `si_increment_L2_convergence` identifies the Itô remainder as the
`L²` limit of left-point stochastic sums. `itoRemainder_adapted` obtains
adaptedness from the same approximation. The public martingale theorem is now
the generic martingale theorem for `TextbookStochasticIntegral`, so no separate
term-by-term martingale proof lives here.

For partition 0 = t₀ < t₁ < ... < tₙ = T, construct simple process:
  H_n(s) = ∂_x f(tᵢ, X_{tᵢ}) · σ_{tᵢ}  on [tᵢ, tᵢ₊₁)

Then: stoch_int(T) - ∫ H_n dW_T = error terms → 0 in L².

Error decomposition:
- Taylor remainder: controlled by ‖f''‖_∞ · |ΔX|³
- Weighted QV: Σ f''·σ² · [(ΔW)² - Δt] → 0 (weighted_qv_L2_convergence)
- Riemann sum error: Σ g(tᵢ)Δt - ∫ g ds → 0
- Cross terms: (Δt)·(ΔW) terms are O(Δt^{3/2})

## Main results

- `siIncrementApprox`: left-point stochastic sums
- `si_increment_L2_convergence`: convergence to the Itô remainder in `L²`
- `itoRemainder_adapted`: adaptedness of the limiting remainder
-/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped NNReal

noncomputable section

namespace SPDE

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Analytic regularity used by the bounded-coefficient Itô formula proof. -/
structure ItoFormulaRegularity {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ) : Prop where
  time_differentiable : ∀ x, Differentiable ℝ (fun t => f t x)
  space_contDiff : ∀ t, ContDiff ℝ 2 (fun x => f t x)
  diffusion_bounded : ∃ M : ℝ, ∀ t ω, |X.diffusion t ω| ≤ M
  drift_bounded : ∃ M : ℝ, ∀ t ω, |X.drift t ω| ≤ M
  space_deriv_bounded : ∃ M : ℝ, ∀ t x, |deriv (fun x => f t x) x| ≤ M
  space_second_deriv_bounded :
    ∃ M : ℝ, ∀ t x, |deriv (deriv (fun x => f t x)) x| ≤ M
  time_deriv_bounded : ∃ M : ℝ, ∀ t x, |deriv (fun s => f s x) t| ≤ M
  time_deriv_continuous :
    Continuous (fun p : ℝ × ℝ => deriv (fun t => f t p.2) p.1)
  space_deriv_continuous :
    Continuous (fun p : ℝ × ℝ => deriv (fun x => f p.1 x) p.2)
  space_second_deriv_continuous :
    Continuous (fun p : ℝ × ℝ => deriv (deriv (fun x => f p.1 x)) p.2)

/-- Derivative of a C² function is continuous. -/
theorem contDiff_two_deriv_continuous {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.continuous

/-- Bound on integral of bounded function over [0, u] ⊂ [0, T]. -/
private lemma integral_abs_le_of_bdd (g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ s, ‖g s‖ ≤ C) (u T : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) :
    ‖∫ s in Set.Icc 0 u, g s ∂volume‖ ≤ C * T := by
  have h_meas : volume (Set.Icc (0 : ℝ) u) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  calc ‖∫ s in Set.Icc 0 u, g s ∂volume‖
      ≤ C * (volume (Set.Icc (0 : ℝ) u)).toReal :=
        norm_setIntegral_le_of_norm_le_const h_meas (fun s _ => hg s)
    _ = C * u := by
        rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hu]
    _ ≤ C * T := by nlinarith

/-- Bound on |Σ cᵢ · dᵢ| when |cᵢ| ≤ C and dᵢ ≥ 0: |Σ cᵢ dᵢ| ≤ C · Σ dᵢ.
    Used for sums like |Σ ½f'' · ΔX²| ≤ ½Mf'' · Sk. -/
private lemma abs_sum_mul_le_of_abs_le_nonneg {ι : Type*} {s : Finset ι}
    {c : ι → ℝ} {d : ι → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hc : ∀ i ∈ s, |c i| ≤ C) (hd : ∀ i ∈ s, 0 ≤ d i) :
    |∑ i ∈ s, c i * d i| ≤ C * ∑ i ∈ s, d i := by
  have h1 : |∑ i ∈ s, c i * d i| ≤ ∑ i ∈ s, |c i * d i| :=
    Finset.abs_sum_le_sum_abs (fun i => c i * d i) s
  have h2 : ∀ i ∈ s, |c i * d i| ≤ C * d i := fun i hi => by
    rw [abs_mul, abs_of_nonneg (hd i hi)]
    exact mul_le_mul_of_nonneg_right (hc i hi) (hd i hi)
  have h3 : ∑ i ∈ s, |c i * d i| ≤ ∑ i ∈ s, C * d i :=
    Finset.sum_le_sum h2
  have h4 : ∑ i ∈ s, C * d i = C * ∑ i ∈ s, d i :=
    (Finset.mul_sum s (fun i => d i) C).symm
  linarith

/-- min(·, c) is non-expansive: min b c - min a c ≤ b - a when a ≤ b -/
private lemma min_sub_min_le_sub {a b c : ℝ} (h : a ≤ b) :
    min b c - min a c ≤ b - a := by
  simp only [min_def]; split_ifs <;> linarith

/-- Geometry of one cell in a uniform partition capped at `u`. -/
private lemma capped_partition_cell_geometry {T u : ℝ} {N : ℕ}
    (hT : 0 < T) (hu : 0 ≤ u) (hN : 0 < N) (i : Fin N) :
    let lo := min ((i : ℝ) * T / (N : ℝ)) u
    let hi := min (((i : ℝ) + 1) * T / (N : ℝ)) u
    lo ≤ hi ∧ 0 ≤ lo ∧ hi ≤ u ∧ hi - lo ≤ T / (N : ℝ) ∧
      Set.Icc lo hi ⊆ Set.Icc 0 u := by
  dsimp only
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hi_le : (i : ℝ) * T / (N : ℝ) ≤ ((i : ℝ) + 1) * T / (N : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hT.le) hN_real.le
  have hτ_le : min ((i : ℝ) * T / (N : ℝ)) u ≤
      min (((i : ℝ) + 1) * T / (N : ℝ)) u :=
    min_le_min hi_le le_rfl
  have hτ_lo_nn : 0 ≤ min ((i : ℝ) * T / (N : ℝ)) u :=
    le_min (by positivity) hu
  have hτ_hi_le_u := min_le_right (((i : ℝ) + 1) * T / (N : ℝ)) u
  have hstep : (((i : ℝ) + 1) * T / (N : ℝ)) -
      (i : ℝ) * T / (N : ℝ) = T / (N : ℝ) := by ring
  have hwidth : min (((i : ℝ) + 1) * T / (N : ℝ)) u -
      min ((i : ℝ) * T / (N : ℝ)) u ≤ T / (N : ℝ) :=
    (min_sub_min_le_sub hi_le).trans_eq hstep
  exact ⟨hτ_le, hτ_lo_nn, hτ_hi_le_u, hwidth,
    Set.Icc_subset_Icc hτ_lo_nn hτ_hi_le_u⟩

/-- MVT bound: f Lipschitz in time direction -/
private lemma time_lipschitz {f : ℝ → ℝ → ℝ} {Mft : ℝ}
    (hf_t : ∀ x, Differentiable ℝ (fun t => f t x))
    (hMft : ∀ t x, |deriv (fun s => f s x) t| ≤ Mft) (a b y : ℝ) :
    |f a y - f b y| ≤ Mft * |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hf_t y) t)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hMft t y)
    convex_univ (Set.mem_univ a) (Set.mem_univ b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  rwa [abs_sub_comm (f b y), abs_sub_comm b] at this

/-- A continuous real-valued path on `[0,u]` has a positive uniform absolute bound. -/
private lemma exists_pos_abs_bound_on_Icc {g : ℝ → ℝ} {u : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 u)) :
    ∃ R : ℝ, 0 < R ∧ ∀ s ∈ Set.Icc (0 : ℝ) u, |g s| ≤ R := by
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hg).isBounded.subset_closedBall 0
  exact ⟨max R₀ 1, by positivity, fun s hs => by
    have := hR₀ ⟨s, hs, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (Real.norm_eq_abs _ ▸ this).trans (le_max_left _ _)⟩

/-! ## Integral infrastructure for Riemann sum convergence -/

/-- Convert a Fin sum of f(↑i) to a Finset.range sum of f(i). -/
private lemma fin_sum_eq_range_sum {n : ℕ} (f : ℕ → ℝ) :
    ∑ i : Fin n, f ↑i = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Finset.sum_range_succ]

/-- Integral splitting for capped partition: ∫₀ᵘ g = Σᵢ ∫_{τᵢ}^{τᵢ₊₁} g
    where τᵢ = min(i·T/(n+1), u).
    Uses `sum_integral_adjacent_intervals` from Mathlib with Icc↔interval conversion. -/
private lemma integral_eq_sum_capped_intervals {g : ℝ → ℝ} {n : ℕ} {T u : ℝ}
    (hg : IntegrableOn g (Set.Icc 0 u) volume)
    (hT : 0 < T) (hu : 0 ≤ u) (huT : u ≤ T) :
    ∫ s in Set.Icc 0 u, g s ∂volume =
    ∑ i : Fin (n + 1), ∫ s in Set.Icc
      (min (↑(i : ℕ) * T / ↑(n + 1)) u)
      (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), g s ∂volume := by
  -- Define τ(i) = min(i * T / (n+1), u)
  let τ : ℕ → ℝ := fun i => min (↑i * T / ↑(n + 1)) u
  -- τ is monotone
  have hτ_mono : Monotone τ := by
    intro i j hij
    apply min_le_min _ le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) < ↑(n + 1)).le
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT.le
  -- τ(0) = 0
  have hτ0 : τ 0 = 0 := by simp [τ, min_eq_left hu]
  -- τ(n+1) = u
  have hτn : τ (n + 1) = u := by
    simp only [τ]
    rw [show (↑(n + 1) : ℝ) * T / ↑(n + 1) = T from by field_simp]
    exact min_eq_right huT
  -- Icc ↔ interval integral conversion
  have hicc_eq : ∀ {a b : ℝ}, a ≤ b →
      ∫ s in Set.Icc a b, g s ∂volume = ∫ s in a..b, g s := by
    intro a b hab
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
  -- Sub-interval integrability
  have hint : ∀ k < n + 1, IntervalIntegrable g volume (τ k) (τ (k + 1)) := by
    intro k hk
    apply IntegrableOn.intervalIntegrable
    rw [Set.uIcc_of_le (hτ_mono (Nat.le_succ k))]
    exact hg.mono_set (Set.Icc_subset_Icc
      (by rw [← hτ0]; exact hτ_mono (Nat.zero_le _))
      (by rw [← hτn]; exact hτ_mono (by omega)))
  -- Main proof chain
  calc ∫ s in Set.Icc 0 u, g s ∂volume
      = ∫ s in (0 : ℝ)..u, g s := hicc_eq hu
    _ = ∫ s in (τ 0)..(τ (n + 1)), g s := by rw [hτ0, hτn]
    _ = ∑ k ∈ Finset.range (n + 1), ∫ x in (τ k)..(τ (k + 1)), g x := by
          rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    _ = ∑ i : Fin (n + 1), (fun j => ∫ x in (τ j)..(τ (j + 1)), g x) ↑i := by
          rw [← fin_sum_eq_range_sum]
    _ = ∑ i : Fin (n + 1), ∫ x in (τ ↑i)..(τ (↑i + 1)), g x := by
          congr
    _ = ∑ i : Fin (n + 1), ∫ s in Set.Icc (τ ↑i) (τ (↑i + 1)), g s ∂volume := by
          congr 1; ext ⟨i, hi⟩
          exact (hicc_eq (hτ_mono (Nat.le_succ i))).symm
    _ = ∑ i : Fin (n + 1), ∫ s in Set.Icc
          (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), g s ∂volume := by
          congr 1; ext ⟨i, hi⟩; dsimp only [τ]; push_cast; ring_nf

/-- FTC on closed interval: g(b) - g(a) = ∫ s in Icc a b, deriv g s
    for differentiable g with continuous derivative.
    Follows from `intervalIntegral.integral_eq_sub_of_hasDerivAt`
    with conversion between interval and set integral. -/
private lemma ftc_set_integral {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Continuous (deriv g)) {a b : ℝ} (hab : a ≤ b) :
    g b - g a = ∫ s in Set.Icc a b, deriv g s ∂volume := by
  symm
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hg x)
    (hg'.intervalIntegrable a b)

/-- Telescoping sum for Fin: Σᵢ (f(i+1) - f(i)) = f(n) - f(0). -/
private lemma fin_sum_telescoping (f : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, (f (↑i + 1) - f ↑i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

/-- Telescoping: Σ (τᵢ₊₁ - τᵢ) = u for capped partition.
    Proof: Σᵢ₌₀ⁿ (τᵢ₊₁ - τᵢ) = τₙ₊₁ - τ₀ = min(T,u) - min(0,u) = u - 0 = u. -/
private lemma sum_capped_partition_widths {n : ℕ} {T u : ℝ}
    (hT : 0 < T) (hu : 0 ≤ u) (huT : u ≤ T) :
    ∑ i : Fin (n + 1), (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
      min (↑(i : ℕ) * T / ↑(n + 1)) u) = u := by
  -- Define τ(i) = min(i * T / (n+1), u)
  let τ : ℕ → ℝ := fun i => min (↑i * T / ↑(n + 1)) u
  -- Rewrite summand to match τ(i+1) - τ(i)
  have hsummand : ∀ i : Fin (n + 1),
      min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u - min (↑(i : ℕ) * T / ↑(n + 1)) u =
      τ ((i : ℕ) + 1) - τ (i : ℕ) := by
    intro i; simp only [τ, Nat.cast_add, Nat.cast_one]
  simp_rw [hsummand]
  -- Apply telescoping
  rw [fin_sum_telescoping τ (n + 1)]
  -- τ(n+1) - τ(0) = u - 0 = u
  simp only [τ]
  have h0 : min (↑(0 : ℕ) * T / ↑(n + 1)) u = 0 := by
    simp [min_eq_left hu]
  have hn : min (↑(n + 1) * T / ↑(n + 1)) u = u := by
    have hpos : (↑(n + 1) : ℝ) ≠ 0 := ne_of_gt (by positivity)
    rw [show (↑(n + 1) : ℝ) * T / ↑(n + 1) = T from by field_simp]
    exact min_eq_right huT
  rw [h0, hn, sub_zero]

/-- Partition error bound: if each sub-integral is within C·Δτᵢ of the corresponding cᵢ,
    then the total error |∫g - Σcᵢ| ≤ C·u. Abstracts the common pattern in E1 and E2. -/
private lemma partition_error_bound {g : ℝ → ℝ} {n : ℕ} {T u C : ℝ}
    {c : Fin (n + 1) → ℝ}
    (hg_int : IntegrableOn g (Set.Icc 0 u) volume)
    (_hC : 0 ≤ C) (hT : 0 < T) (hu : 0 ≤ u) (huT : u ≤ T)
    (hbound : ∀ i : Fin (n + 1),
        |∫ s in Set.Icc
          (min (↑(i : ℕ) * T / ↑(n + 1)) u) (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          g s ∂volume - c i| ≤
        C * (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u - min (↑(i : ℕ) * T / ↑(n + 1)) u)) :
    |∫ s in Set.Icc 0 u, g s ∂volume - ∑ i : Fin (n + 1), c i| ≤ C * u := by
  rw [integral_eq_sum_capped_intervals hg_int hT hu huT, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin (n + 1), _|
      ≤ ∑ i : Fin (n + 1), |∫ s in Set.Icc
          (min (↑(i : ℕ) * T / ↑(n + 1)) u) (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          g s ∂volume - c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1),
          C * (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
            min (↑(i : ℕ) * T / ↑(n + 1)) u) :=
        Finset.sum_le_sum fun i _ => hbound i
    _ = C * u := by
        rw [← Finset.mul_sum]
        exact congrArg (C * ·) (sum_capped_partition_widths hT hu huT)

/-! ## Second derivative continuity -/

/-- The second derivative of a C² function is continuous. -/
theorem contDiff_two_snd_deriv_continuous {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (deriv (deriv f)) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2).2.2.continuous

/-! ## SI-increment martingale approach

Instead of approximating the Itô formula remainder via simple stochastic integrals
of the partition process f'(tᵢ)·σ(tᵢ) (which requires σ-continuity in time to
converge in L²), we directly use the stochastic integral increments
ΔSIᵢ = SI(tᵢ₊₁) - SI(tᵢ).

Define: M_n(u) = Σᵢ f'ₓ(tᵢ, X_{tᵢ}) · [SI(min(tᵢ₊₁, u)) - SI(min(tᵢ, u))]

**Martingale property**: For 0 ≤ v ≤ u and A ∈ F_v,
  ∫_A M_n(u) = ∫_A M_n(v)
follows term-by-term from SI being a martingale and f'(X_{tᵢ}) being F_{tᵢ}-adapted,
via `stoch_integral_martingale` + `integral_mul_eq_zero_of_setIntegral_eq_zero`.

**L² convergence**: M_n(u) → itoRemainderModel(u) in L² as mesh → 0.
The error decomposes as:
- Riemann sum errors for ∂_t f and f'·μ (bounded integrands, mesh → 0)
- Weighted QV error: Σ ½f''·(ΔX)² → ∫ ½f''·σ² ds (QV convergence)
- Taylor remainders: Σ Rᵢ → 0 (proved in `taylor_remainder_L2_convergence`)

None of these require σ-continuity in time. -/

/-- The SI-increment approximation to the Itô formula remainder.
    For uniform partition 0 = t₀ < t₁ < ... < t_{n+1} = T, at time u:
    M_n(u, ω) = Σᵢ f'ₓ(tᵢ, X_{tᵢ}(ω)) · [SI(min(tᵢ₊₁, u), ω) - SI(min(tᵢ, u), ω)]
    where tᵢ = i · T / (n+1). -/
def siIncrementApprox {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin (n + 1),
    deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
      (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω) *
    (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
     X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)

/-- The SI-increment approximation at time `u` is `F_u`-measurable. -/
theorem si_increment_adapted {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    @Measurable Ω ℝ (F.σ_algebra u) _ (siIncrementApprox X f T n u) := by
  unfold siIncrementApprox
  apply Finset.measurable_sum
  intro i _
  let ti : ℝ := ↑(i : ℕ) * T / ↑(n + 1)
  let ti1 : ℝ := (↑(i : ℕ) + 1) * T / ↑(n + 1)
  have hti_nn : 0 ≤ ti := by
    dsimp [ti]
    positivity
  have hti1_nn : 0 ≤ ti1 := by
    dsimp [ti1]
    positivity
  have hti_le_ti1 : ti ≤ ti1 := by
    dsimp [ti, ti1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (↑(i : ℕ) : ℝ) ≤ ↑(i : ℕ) + 1) hT)
      (Nat.cast_nonneg _)
  by_cases htiu : ti ≤ u
  · have hcoeff : @Measurable Ω ℝ (F.σ_algebra u) _
        (fun ω => deriv (fun x => f ti x) (X.process ti ω)) :=
      (contDiff_two_deriv_continuous (hf_x ti)).measurable.comp
        ((X.process_adapted ti).mono (F.mono ti u htiu) le_rfl)
    have hsi1 : @Measurable Ω ℝ (F.σ_algebra u) _
        (X.stoch_integral (min ti1 u)) :=
      (X.stoch_integral_adapted (min ti1 u) (le_min hti1_nn hu)).mono
        (F.mono _ u (min_le_right _ _)) le_rfl
    have hsi0 : @Measurable Ω ℝ (F.σ_algebra u) _
        (X.stoch_integral (min ti u)) :=
      (X.stoch_integral_adapted (min ti u) (le_min hti_nn hu)).mono
        (F.mono _ u (min_le_right _ _)) le_rfl
    simpa [ti, ti1] using hcoeff.mul (hsi1.sub hsi0)
  · have huti : u ≤ ti := le_of_not_ge htiu
    have huti1 : u ≤ ti1 := huti.trans hti_le_ti1
    have hzero : (fun ω =>
        deriv (fun x => f ti x) (X.process ti ω) *
          (X.stoch_integral (min ti1 u) ω -
           X.stoch_integral (min ti u) ω)) = fun _ => 0 := by
      ext ω
      rw [min_eq_right huti1, min_eq_right huti, sub_self, mul_zero]
    have hzero' : (fun ω =>
        deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
          (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω) *
          (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
           X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)) =
        fun _ => 0 := by
      simpa [ti, ti1] using hzero
    rw [hzero']
    exact measurable_const

/-- The SI-increment approximation is integrable at each time u ≥ 0.
    Each term is bounded f'(X_{tᵢ}) (bounded by Mf') times an SI increment
    (L²-integrable hence L¹ on probability space). The finite sum is integrable. -/
theorem si_increment_integrable {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (hf_x_bdd : ∃ M : ℝ, ∀ t x, |deriv (fun x => f t x) x| ≤ M)
    (T : ℝ) (_hT : 0 ≤ T) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    Integrable (siIncrementApprox X f T n u) μ := by
  -- Each term: bounded × integrable = integrable
  -- f'(X_{t_i}) is bounded by Mf', SI increments are L¹ (from L²)
  unfold siIncrementApprox
  apply integrable_finset_sum
  intro i _
  obtain ⟨Mf', hMf'⟩ := hf_x_bdd
  -- The SI values are integrable at nonneg times
  have h_nn1 : 0 ≤ min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u :=
    le_min (by positivity) hu
  have h_nn2 : 0 ≤ min (↑(i : ℕ) * T / ↑(n + 1)) u :=
    le_min (by positivity) hu
  have hSI_int := (X.stoch_integral_integrable _ h_nn1).sub
    (X.stoch_integral_integrable _ h_nn2)
  -- f'(X_{t_i}) is bounded and measurable
  have hf'_meas : Measurable (fun ω =>
      deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω)) :=
    (contDiff_two_deriv_continuous (hf_x _)).measurable.comp
      ((X.process_adapted _).mono (F.le_ambient _) le_rfl)
  exact hSI_int.bdd_mul hf'_meas.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hMf' _ _)

/-- The squared difference (M_n(u) - itoRemainderModel(u))² is integrable.
    Follows from (a-b)² ≤ 2a²+2b², both terms being integrable. -/
theorem si_increment_diff_sq_integrable {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (hf_x_bdd : ∃ M : ℝ, ∀ t x, |deriv (fun x => f t x) x| ≤ M)
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (hrem_int : Integrable (itoRemainderModel X f u) μ)
    (hrem_sq_int : Integrable (fun ω => (itoRemainderModel X f u ω)^2) μ) :
    Integrable (fun ω => (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) ^ 2) μ := by
  -- (a - b)² ≤ 2a² + 2b²
  have hM_int := si_increment_integrable X f hf_x hf_x_bdd T hT n u hu
  have hdiff_int := hM_int.sub hrem_int
  -- Need AEStronglyMeasurable for the square
  have hasm : AEStronglyMeasurable
      (fun ω => (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) ^ 2) μ :=
    (hdiff_int.aestronglyMeasurable.mul hdiff_int.aestronglyMeasurable).congr
      (ae_of_all _ fun ω => by
        show (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) *
          (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) =
          (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) ^ 2
        ring)
  -- Use MemLp 2 approach: show M_n ∈ L² and R ∈ L², then difference ∈ L²
  -- itoRemainderModel ∈ L²
  have hR_memLp : MemLp (itoRemainderModel X f u) 2 μ :=
    (memLp_two_iff_integrable_sq hrem_int.aestronglyMeasurable).mpr hrem_sq_int
  -- Suffices to show siIncrementApprox ∈ L²
  suffices hM_memLp : MemLp (siIncrementApprox X f T n u) 2 μ by
    have hdiff_memLp := hM_memLp.sub hR_memLp
    exact (memLp_two_iff_integrable_sq hdiff_memLp.1).mp hdiff_memLp
  -- siIncrementApprox = Σᵢ f'(X_{tᵢ}) · ΔSI_i, each term ∈ L²
  unfold siIncrementApprox
  apply memLp_finset_sum
  intro i _
  -- f'(X_{tᵢ}) is bounded, SI increment is L²
  obtain ⟨Mf', hMf'⟩ := hf_x_bdd
  have h_nn1 : 0 ≤ min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u :=
    le_min (by positivity) hu
  have h_nn2 : 0 ≤ min (↑(i : ℕ) * T / ↑(n + 1)) u :=
    le_min (by positivity) hu
  -- SI increment is L²
  have hSI_memLp : MemLp (fun ω =>
      X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
      X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) 2 μ :=
    ((memLp_two_iff_integrable_sq
        (X.stoch_integral_integrable _ h_nn1).aestronglyMeasurable).mpr
      (X.stoch_integral_sq_integrable _ h_nn1)).sub
    ((memLp_two_iff_integrable_sq
        (X.stoch_integral_integrable _ h_nn2).aestronglyMeasurable).mpr
      (X.stoch_integral_sq_integrable _ h_nn2))
  -- f'(X_{tᵢ}) · ΔSI ∈ L²: bounded × L² → L²
  have hf'_meas : AEStronglyMeasurable (fun ω =>
      deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω)) μ :=
    ((contDiff_two_deriv_continuous (hf_x _)).measurable.comp
      ((X.process_adapted _).mono (F.le_ambient _) le_rfl)).aestronglyMeasurable
  -- Use: if g is bounded and h ∈ L², then g·h ∈ L²
  -- Proof: ∫|g·h|² = ∫ g²·h² ≤ M²·∫|h|², hence MemLp 2
  have hprod_asm : AEStronglyMeasurable (fun ω =>
      deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω) *
      (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)) μ :=
    hf'_meas.mul hSI_memLp.1
  rw [memLp_two_iff_integrable_sq hprod_asm]
  have hsq_eq : (fun ω => (deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω) *
      (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)) ^ 2) =
    (fun ω => (deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω)) ^ 2 *
      (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) := by
    ext ω; ring
  rw [hsq_eq]
  -- ΔSI² is integrable (from MemLp 2)
  have hSI_sq_int : Integrable (fun ω =>
      (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hSI_memLp.1).mp hSI_memLp
  have hf'_sq_asm : AEStronglyMeasurable (fun ω =>
      (deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω)) ^ 2) μ :=
    (hf'_meas.mul hf'_meas).congr (ae_of_all _ fun ω => by simp [Pi.mul_apply, sq])
  exact hSI_sq_int.bdd_mul (c := Mf' ^ 2)
    hf'_sq_asm
    (ae_of_all _ fun ω => by
      simp only [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMf' _ _) 2)

/-- Four-term Cauchy-Schwarz: (a+b+c-d)² ≤ 4(a²+b²+c²+d²).
    Follows from the identity (a+b+c-d)² + (a-b)² + ... = 4(a²+b²+c²+d²)
    minus the nonnegative terms. -/
private lemma four_sq_sub_bound (a b c d : ℝ) :
    (a + b + c - d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a + d),
             sq_nonneg (b - c), sq_nonneg (b + d), sq_nonneg (c + d)]

/-! ### Error decomposition for L² convergence

The error siIncrementApprox(u) - itoRemainderModel(u) decomposes via the telescope
identity f(u,X_u) - f(0,X_0) = Σ [spatial + time changes], combined with Taylor
expansion of the spatial changes into:

  error = E₁ + E₂ + E₃ - E₄

where:
- E₁ = ∫₀ᵘ ∂_t f(s,X_s) ds - Σ [f(τᵢ₊₁,X(τᵢ₊₁)) - f(τᵢ,X(τᵢ₊₁))]   (time Riemann)
- E₂ = ∫₀ᵘ f'(s,X_s)μ(s) ds - Σ f'(τᵢ,X(τᵢ))·ΔDᵢ                       (drift Riemann)
- E₃ = ∫₀ᵘ ½f''(s,X_s)σ²(s) ds - Σ ½f''(τᵢ,X(τᵢ))·(ΔXᵢ)²               (QV error)
- E₄ = Σ Rᵢ  (Taylor remainders)

with τᵢ = min(tᵢ, u), ΔXᵢ = X(τᵢ₊₁) - X(τᵢ), ΔDᵢ = ∫_{τᵢ}^{τᵢ₊₁} μ ds.

Each E[Eₖ²] → 0 as mesh → 0. We bound E[error²] ≤ 4Σ E[Eₖ²] via (a+b+c+d)² ≤ 4(a²+b²+c²+d²). -/

/-- Per-summand telescope algebra: S1 + S2 + S3 + S4 + f'·ΔSI = g_{i+1} - g_i,
    given ΔSI = ΔX - ΔD (from integral form). -/
private lemma summand_telescope_algebra
    (ftu_xu ft_xu ft_xi fprime_xi dx dd dsi half_fpp_xi : ℝ)
    (h_si : dsi = dx - dd) :
    -- S1          + S2              + S3                  + S4 (= spatial Taylor remainder)           + SI
    (ftu_xu - ft_xu) + (fprime_xi * dd) + (half_fpp_xi * dx ^ 2) +
    (ft_xu - ft_xi - fprime_xi * dx - half_fpp_xi * dx ^ 2) +
    (fprime_xi * dsi) = ftu_xu - ft_xi := by
  rw [h_si]; ring

/-- When t_i ≤ u, min(t_i, u) = t_i so unclamped = clamped.
    When t_i > u, both min endpoints equal u so ΔSI = 0.
    In both cases: f'(unclamped) * ΔSI = f'(clamped) * ΔSI. -/
private lemma fprime_unclamped_clamped_si
    {t_i : ℝ} {u : ℝ} (fprime_uc fprime_c dsi : ℝ)
    (h_eq : t_i ≤ u → fprime_uc = fprime_c)
    (h_zero : u < t_i → dsi = 0) :
    fprime_uc * dsi = fprime_c * dsi := by
  by_cases h : t_i ≤ u
  · rw [h_eq h]
  · push_neg at h; rw [h_zero h, mul_zero, mul_zero]

/-- Telescope lemma for sums over Fin: ∑ᵢ (g(i+1) - g(i)) = g(n) - g(0). -/
private lemma fin_sum_sub_telescope (g : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, (g (↑i + 1) - g ↑i) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- If four sequences each tend to 0, then 4·(f₁²+f₂²+f₃²+f₄²) → 0.
    Used to decompose the Itô error bound into individual error term convergences. -/
private lemma tendsto_four_sq_sum {f1 f2 f3 f4 : ℕ → ℝ}
    (h1 : Tendsto f1 atTop (nhds 0))
    (h2 : Tendsto f2 atTop (nhds 0))
    (h3 : Tendsto f3 atTop (nhds 0))
    (h4 : Tendsto f4 atTop (nhds 0)) :
    Tendsto (fun k => 4 * ((f1 k) ^ 2 + (f2 k) ^ 2 + (f3 k) ^ 2 + (f4 k) ^ 2))
      atTop (nhds 0) := by
  have zpow : (0 : ℝ) ^ 2 = 0 := by norm_num
  have h1' : Tendsto (fun k => (f1 k) ^ 2) atTop (nhds 0) := by
    have := h1.pow 2; rw [zpow] at this; exact this
  have h2' : Tendsto (fun k => (f2 k) ^ 2) atTop (nhds 0) := by
    have := h2.pow 2; rw [zpow] at this; exact this
  have h3' : Tendsto (fun k => (f3 k) ^ 2) atTop (nhds 0) := by
    have := h3.pow 2; rw [zpow] at this; exact this
  have h4' : Tendsto (fun k => (f4 k) ^ 2) atTop (nhds 0) := by
    have := h4.pow 2; rw [zpow] at this; exact this
  have hsum := ((h1'.add h2').add h3').add h4'
  simp only [add_zero] at hsum
  simpa only [mul_zero] using Tendsto.mul (tendsto_const_nhds (x := (4 : ℝ))) hsum

private lemma tendsto_zero_of_sq {x : ℕ → ℝ}
    (h : Tendsto (fun n => (x n) ^ 2) atTop (nhds 0)) :
    Tendsto x atTop (nhds 0) := by
  have h_abs : Tendsto (fun n => |x n|) atTop (nhds 0) := by
    have h_sqrt := (Real.continuous_sqrt.tendsto 0).comp h
    change Tendsto (fun n => Real.sqrt ((x n) ^ 2)) atTop
      (nhds (Real.sqrt 0)) at h_sqrt
    simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] using h_sqrt
  rw [Metric.tendsto_atTop] at h_abs ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h_abs ε hε
  exact ⟨N, fun n hn => by
    simpa [Real.dist_eq] using hN n hn⟩

/-- Algebraic identity for Itô error decomposition.
    Given: integral splitting, remainder definition, and sum decomposition,
    concludes SI - Rem = (∫a - S1) + (∫b - S2) + (∫c - S3) - S4. -/
private lemma error_decomp_algebra
    (SI Rem int_abc int_a int_b int_c S1 S2 S3 S4 gu g0 : ℝ)
    (h_split : int_abc = int_a + int_b + int_c)
    (h_rem : Rem = gu - g0 - int_abc)
    (h_sum : S1 + S2 + S3 + S4 + SI = gu - g0) :
    SI - Rem = (int_a - S1) + (int_b - S2) + (int_c - S3) - S4 := by
  linarith

/-- The uniform partition time, capped at the evaluation time. -/
private def cappedPartitionTime (T : ℝ) (n : ℕ) (i u : ℝ) : ℝ :=
  min (i * T / ((n + 1 : ℕ) : ℝ)) u

/-- Uniform partition points, including the right endpoint of the last cell,
    lie below the terminal time. -/
private lemma partitionPoint_le_terminal (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (i : Fin (n + 1)) :
    ((i : ℝ) + 1) * T / (n + 1 : ℝ) ≤ T := by
  have hi_nat : (i : ℕ) + 1 ≤ n + 1 := by omega
  have hi : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hi_nat
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
  calc
    ((i : ℝ) + 1) * T ≤ ((n : ℝ) + 1) * T :=
      mul_le_mul_of_nonneg_right hi hT
    _ = T * (↑n + 1) := by ring

private lemma partitionPoint_left_le_terminal (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (i : Fin (n + 1)) :
    (i : ℝ) * T / (n + 1 : ℝ) ≤ T := by
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : (i : ℝ) ≤ (i : ℝ) + 1) hT)
    (by positivity : (0 : ℝ) ≤ n + 1)).trans
      (partitionPoint_le_terminal T hT n i)

private lemma cappedPartitionTime_terminal_left (T : ℝ) (hT : 0 ≤ T)
    (n : ℕ) (i : Fin (n + 1)) :
    cappedPartitionTime T n i T = (i : ℝ) * T / (n + 1 : ℝ) :=
  by
    unfold cappedPartitionTime
    norm_num only [Nat.cast_add, Nat.cast_one]
    exact min_eq_left (partitionPoint_left_le_terminal T hT n i)

private lemma cappedPartitionTime_terminal_right (T : ℝ) (hT : 0 ≤ T)
    (n : ℕ) (i : Fin (n + 1)) :
    cappedPartitionTime T n ((i : ℝ) + 1) T =
      ((i : ℝ) + 1) * T / (n + 1 : ℝ) :=
  by
    unfold cappedPartitionTime
    norm_num only [Nat.cast_add, Nat.cast_one]
    exact min_eq_left (partitionPoint_le_terminal T hT n i)

/-- Time Riemann error in the partition proof. -/
private noncomputable def itoTimeError {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  (∫ s in Set.Icc 0 u, deriv (fun t => f t (X.process s ω)) s ∂volume) -
    ∑ i : Fin (n + 1),
      (f (cappedPartitionTime T n ((i : ℝ) + 1) u)
          (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω) -
       f (cappedPartitionTime T n i u)
          (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω))

/-- Drift Riemann error in the partition proof. -/
private noncomputable def itoDriftError {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  (∫ s in Set.Icc 0 u,
      deriv (fun x => f s x) (X.process s ω) * X.drift s ω ∂volume) -
    ∑ i : Fin (n + 1),
      deriv (fun x => f (cappedPartitionTime T n i u) x)
          (X.process (cappedPartitionTime T n i u) ω) *
        (∫ s in Set.Icc (cappedPartitionTime T n i u)
            (cappedPartitionTime T n ((i : ℝ) + 1) u),
          X.drift s ω ∂volume)

/-- Weighted quadratic-variation error in the partition proof. -/
private noncomputable def itoQVError {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  (∫ s in Set.Icc 0 u,
      (1 / 2) * deriv (deriv (fun x => f s x)) (X.process s ω) *
        (X.diffusion s ω) ^ 2 ∂volume) -
    ∑ i : Fin (n + 1),
      (1 / 2) *
        deriv (deriv (fun x => f (cappedPartitionTime T n i u) x))
          (X.process (cappedPartitionTime T n i u) ω) *
        (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω -
          X.process (cappedPartitionTime T n i u) ω) ^ 2

/-- Summed second-order Taylor remainder in the partition proof. -/
private noncomputable def itoTaylorError {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin (n + 1),
    (f (cappedPartitionTime T n i u)
        (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω) -
     f (cappedPartitionTime T n i u)
        (X.process (cappedPartitionTime T n i u) ω) -
     deriv (fun x => f (cappedPartitionTime T n i u) x)
        (X.process (cappedPartitionTime T n i u) ω) *
       (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω -
        X.process (cappedPartitionTime T n i u) ω) -
     (1 / 2) *
       deriv (deriv (fun x => f (cappedPartitionTime T n i u) x))
         (X.process (cappedPartitionTime T n i u) ω) *
       (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω -
        X.process (cappedPartitionTime T n i u) ω) ^ 2)

/-- The finite Taylor-remainder sum is measurable as a function of `ω`. -/
private lemma itoTaylorError_aesm {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (T : ℝ) (n : ℕ) (u : ℝ) :
    AEStronglyMeasurable (itoTaylorError X f T n u) μ := by
  let r : Fin (n + 1) → Ω → ℝ := fun i ω =>
    f (cappedPartitionTime T n i u)
        (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω) -
      f (cappedPartitionTime T n i u)
        (X.process (cappedPartitionTime T n i u) ω) -
      deriv (fun x => f (cappedPartitionTime T n i u) x)
          (X.process (cappedPartitionTime T n i u) ω) *
        (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω -
          X.process (cappedPartitionTime T n i u) ω) -
      (1 / 2) *
        deriv (deriv (fun x => f (cappedPartitionTime T n i u) x))
          (X.process (cappedPartitionTime T n i u) ω) *
        (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω -
          X.process (cappedPartitionTime T n i u) ω) ^ 2
  change AEStronglyMeasurable (fun ω => ∑ i, r i ω) μ
  have hr : ∀ i, AEStronglyMeasurable (r i) μ := by
    intro i
    let ti := cappedPartitionTime T n i u
    let ti1 := cappedPartitionTime T n ((i : ℝ) + 1) u
    have hXi := process_aesm X ti
    have hXi1 := process_aesm X ti1
    have hf0 := (hf_x ti).continuous.comp_aestronglyMeasurable hXi
    have hf1 := (hf_x ti).continuous.comp_aestronglyMeasurable hXi1
    have hf' := (contDiff_two_deriv_continuous (hf_x ti)).comp_aestronglyMeasurable hXi
    have hf'' :=
      (contDiff_two_snd_deriv_continuous (hf_x ti)).comp_aestronglyMeasurable hXi
    have hΔX := hXi1.sub hXi
    exact ((hf1.sub hf0).sub (hf'.mul hΔX)).sub
      ((hf''.const_mul (1 / 2)).mul (hΔX.pow 2))
  exact (Finset.aestronglyMeasurable_sum Finset.univ fun i _ => hr i).congr
    (ae_of_all _ fun ω => Finset.sum_apply ω Finset.univ _)

/-- Pathwise integrability needed by the four-term Itô error decomposition. -/
private structure ItoErrorIntegrability {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ) (u : ℝ) : Prop where
  time : ∀ᵐ ω ∂μ, IntegrableOn
    (fun s => deriv (fun t => f t (X.process s ω)) s) (Set.Icc 0 u) volume
  drift : ∀ᵐ ω ∂μ, IntegrableOn
    (fun s => deriv (fun x => f s x) (X.process s ω) * X.drift s ω)
    (Set.Icc 0 u) volume
  diffusion : ∀ᵐ ω ∂μ, IntegrableOn
    (fun s => (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
      (X.diffusion s ω) ^ 2) (Set.Icc 0 u) volume

/-- Continuity and uniform coefficient bounds provide all pathwise integrability
    hypotheses used by the partition error decomposition. -/
private lemma itoErrorIntegrability_of_bounds {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hf_t_cont : Continuous (fun p : ℝ × ℝ => deriv (fun t => f t p.2) p.1))
    (hf'_cont : Continuous (fun p : ℝ × ℝ => deriv (fun x => f p.1 x) p.2))
    (hf''_cont :
      Continuous (fun p : ℝ × ℝ => deriv (deriv (fun x => f p.1 x)) p.2))
    {Mμ Mσ Mf' Mf'' : ℝ}
    (hMμ : ∀ t ω, |X.drift t ω| ≤ Mμ)
    (hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    (hMf' : ∀ t x, |deriv (fun x => f t x) x| ≤ Mf')
    (hMf'' : ∀ t x, |deriv (deriv (fun x => f t x)) x| ≤ Mf'')
    (hMf'_nn : 0 ≤ Mf') (hMf''_nn : 0 ≤ Mf'') :
    ItoErrorIntegrability X f u := by
  have hIcc_finite : volume (Set.Icc (0 : ℝ) u) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [X.process_continuous] with ω hω
    exact (hf_t_cont.comp (continuous_id.prodMk hω)).continuousOn.integrableOn_compact
      isCompact_Icc
  · filter_upwards [X.process_continuous] with ω hω
    exact Integrable.mono'
      (show IntegrableOn (fun _ => Mf' * Mμ) _ _ from integrableOn_const hIcc_finite)
      ((hf'_cont.comp (continuous_id.prodMk hω)).aestronglyMeasurable.restrict.mul
        (X.drift_time_integrable ω u hu).aestronglyMeasurable)
      (ae_of_all _ fun s => le_trans (norm_mul_le _ _) (by
        simp only [Real.norm_eq_abs]
        exact mul_le_mul (hMf' s _) (hMμ s ω) (abs_nonneg _) hMf'_nn))
  · filter_upwards [X.process_continuous] with ω hω
    have h_half_f'' : Continuous (fun s =>
        (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω)) :=
      continuous_const.mul (hf''_cont.comp (continuous_id.prodMk hω))
    exact Integrable.mono'
      (show IntegrableOn (fun _ => 1 / 2 * Mf'' * Mσ ^ 2) _ _ from
        integrableOn_const hIcc_finite)
      (h_half_f''.aestronglyMeasurable.restrict.mul
        (X.diffusion_sq_time_integrable ω u hu).aestronglyMeasurable)
      (ae_of_all _ fun s => by
        have h_abs1 : |1 / 2 * deriv (deriv (fun x => f s x)) (X.process s ω)| =
            1 / 2 * |deriv (deriv (fun x => f s x)) (X.process s ω)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h_abs2 : |(X.diffusion s ω) ^ 2| = (X.diffusion s ω) ^ 2 :=
          abs_of_nonneg (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, h_abs1, h_abs2]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hMf'' s _) (by norm_num))
          (sq_le_sq' (abs_le.mp (hMσ s ω)).1 (abs_le.mp (hMσ s ω)).2)
          (sq_nonneg _)
          (mul_nonneg (by norm_num) hMf''_nn))

/-- The error identity: siIncrementApprox(u) - itoRemainderModel(u) equals
    the sum of time-Riemann + drift-Riemann + QV errors minus the Taylor remainder.

    This follows from the telescope identity
    f(u,X_u) - f(0,X_0) = Σᵢ [f(τᵢ₊₁,X(τᵢ₊₁)) - f(τᵢ,X(τᵢ))]
    split into spatial and time changes, with Taylor expansion of the spatial part.

    The bound is a.e. because the proof uses `integral_form` (X = X₀ + ∫drift + SI)
    which holds a.e. in ω. -/
private lemma ito_error_decomposition {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (_hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (T : ℝ) (hT : 0 < T) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T)
    (hint : ItoErrorIntegrability X f u) :
    ∀ᵐ ω ∂μ,
      (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) ^ 2 ≤
        4 * ((itoTimeError X f T n u ω) ^ 2 +
          (itoDriftError X f T n u ω) ^ 2 +
          (itoQVError X f T n u ω) ^ 2 +
          (itoTaylorError X f T n u ω) ^ 2) := by
  -- Step 0: Get integral_form at all partition times (a.e.)
  -- For each partition time τᵢ = min(i·T/(n+1), u), we need X(τᵢ) = X₀ + ∫drift + SI(τᵢ)
  have h_ae : ∀ᵐ ω ∂μ, ∀ i : Fin (n + 2),
      X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω =
      X.process 0 ω +
      (∫ s in Set.Icc 0 (min (↑(i : ℕ) * T / ↑(n + 1)) u), X.drift s ω ∂volume) +
      X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω := by
    rw [ae_all_iff]; intro i
    exact X.integral_form _ (le_min (by positivity) hu)
  filter_upwards [h_ae, hint.time, hint.drift, hint.diffusion]
    with ω hω hint_t hint_d hint_σ
  -- Name the four error terms
  set E1 := itoTimeError X f T n u ω with hE1_def
  set E2 := itoDriftError X f T n u ω with hE2_def
  set E3 := itoQVError X f T n u ω with hE3_def
  set E4 := itoTaylorError X f T n u ω with hE4_def
  -- Step 1: The error equals E1 + E2 + E3 - E4
  -- (From telescope identity + Taylor expansion + integral_form)
  suffices h_ident : siIncrementApprox X f T n u ω - itoRemainderModel X f u ω =
      E1 + E2 + E3 - E4 by
    -- Step 2: Apply four-term Cauchy-Schwarz inequality
    rw [h_ident]
    exact four_sq_sub_bound E1 E2 E3 E4
  -- Step 1: From integral form (hω), derive ΔSI_i = ΔX_i - (∫₀^{τ_{i+1}} - ∫₀^{τ_i}) drift
  -- where τ_i = min(i·T/(n+1), u)
  have h_delta_si : ∀ i : Fin (n + 1),
      X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
      X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω =
      (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) -
      (∫ s in Set.Icc 0 (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), X.drift s ω ∂volume -
       ∫ s in Set.Icc 0 (min (↑(i : ℕ) * T / ↑(n + 1)) u), X.drift s ω ∂volume) := by
    intro i
    have h1 := hω ⟨i.val + 1, by omega⟩
    have h0 := hω ⟨i.val, by omega⟩
    -- Normalize Nat.cast: ↑(i.val + 1) → ↑i.val + 1, ↑(n + 1) → ↑n + 1
    simp only [Nat.cast_add, Nat.cast_one] at h1 h0 ⊢
    linarith
  -- Step 2: Interval splitting: ∫₀^{τ_{i+1}} - ∫₀^{τ_i} = ∫_{τ_i}^{τ_{i+1}} drift
  have h_drift_split : ∀ i : Fin (n + 1),
      ∫ s in Set.Icc 0 (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), X.drift s ω ∂volume -
      ∫ s in Set.Icc 0 (min (↑(i : ℕ) * T / ↑(n + 1)) u), X.drift s ω ∂volume =
      ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), X.drift s ω ∂volume := by
    intro i
    have h_tau_nn : 0 ≤ min (↑(i : ℕ) * T / ↑(n + 1)) u := le_min (by positivity) hu
    have h_tau_le : min (↑(i : ℕ) * T / ↑(n + 1)) u ≤
        min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u :=
      min_le_min_right u (div_le_div_of_nonneg_right
        (by nlinarith : (↑(i : ℕ) : ℝ) * T ≤ (↑(i : ℕ) + 1) * T) (Nat.cast_nonneg _))
    linarith [setIntegral_Icc_split h_tau_nn h_tau_le
      (X.drift_time_integrable ω _ (le_min (by positivity) hu))]
  -- Step 3: Combined: ΔSI = ΔX - ΔD (drift over [τ_i, τ_{i+1}])
  have h_si_xd : ∀ i : Fin (n + 1),
      X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
      X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω =
      (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) -
      ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), X.drift s ω ∂volume := by
    intro i; linarith [h_delta_si i, h_drift_split i]
  -- Step 4: Integral splitting ∫(a+b+c) = ∫a + ∫b + ∫c
  have h_split : ∫ s in Set.Icc 0 u,
      (deriv (fun t => f t (X.process s ω)) s +
       deriv (fun x => f s x) (X.process s ω) * X.drift s ω +
       (1 / 2) * deriv (deriv (fun x => f s x)) (X.process s ω) *
         (X.diffusion s ω) ^ 2) ∂volume =
    (∫ s in Set.Icc 0 u, deriv (fun t => f t (X.process s ω)) s ∂volume) +
    (∫ s in Set.Icc 0 u, deriv (fun x => f s x) (X.process s ω) *
       X.drift s ω ∂volume) +
    (∫ s in Set.Icc 0 u, (1 / 2) * deriv (deriv (fun x => f s x)) (X.process s ω) *
       (X.diffusion s ω) ^ 2 ∂volume) := by
    have h12 := integral_add hint_t hint_d
    have h123 := integral_add (hint_t.add hint_d) hint_σ
    simp only [Pi.add_apply] at h12 h123
    linarith
  -- Step 5: The identity follows from error_decomp_algebra
  -- We need: h_rem (itoRemainderModel unfolds) and h_sum (combined sum telescopes)
  have h_rem : itoRemainderModel X f u ω = f u (X.process u ω) - f 0 (X.process 0 ω) -
    ∫ s in Set.Icc 0 u,
      (deriv (fun t => f t (X.process s ω)) s +
       deriv (fun x => f s x) (X.process s ω) * X.drift s ω +
       (1 / 2) * deriv (deriv (fun x => f s x)) (X.process s ω) *
         (X.diffusion s ω) ^ 2) ∂volume := rfl
  -- Prove h_ident via telescope identity + linarith
  -- Step A: Define telescope function g and prove endpoints
  let g : ℕ → ℝ := fun j => f (min (↑j * T / ↑(n + 1)) u)
    (X.process (min (↑j * T / ↑(n + 1)) u) ω)
  have hg0 : g 0 = f 0 (X.process 0 ω) := by
    show f (min (↑(0 : ℕ) * T / ↑(n + 1)) u) _ = _
    simp [zero_mul, zero_div, min_eq_left hu]
  have hgn : g (n + 1) = f u (X.process u ω) := by
    show f (min (↑(n + 1) * T / ↑(n + 1)) u) _ = _
    rw [mul_div_cancel_left₀ T (Nat.cast_ne_zero.mpr (by omega : n + 1 ≠ 0)),
        min_eq_right huT]
  -- Step B: Telescope ∑(g(i+1) - g(i)) = f(u,X_u) - f(0,X_0)
  have h_tele : ∑ i : Fin (n + 1), (g (↑i + 1) - g ↑i) =
      f u (X.process u ω) - f 0 (X.process 0 ω) := by
    rw [fin_sum_sub_telescope, hgn, hg0]
  -- Step C: Per-summand identity (unclamped→clamped + algebra = g(i+1) - g(i))
  -- After combining all 5 per-summand contributions and rewriting the unclamped f'
  -- to clamped f', summand_telescope_algebra closes each summand.
  -- We prove h_sum: the 5 sums combined = f(u,X_u) - f(0,X_0)
  -- by unfolding E4 and siIncrementApprox, combining, and telescoping.
  have h_sum : (∑ i : Fin (n + 1),
      (f (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u)
        (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω) -
       f (min (↑(i : ℕ) * T / ↑(n + 1)) u)
        (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω))) +
    (∑ i : Fin (n + 1),
      deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x)
        (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
      (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
        X.drift s ω ∂volume)) +
    (∑ i : Fin (n + 1),
      (1 : ℝ) / 2 * deriv (deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
        (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
      (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) +
    E4 + siIncrementApprox X f T n u ω =
    f u (X.process u ω) - f 0 (X.process 0 ω) := by
    -- Unfold E4 and siIncrementApprox to expose their sums
    rw [hE4_def, itoTaylorError, siIncrementApprox]
    simp only [cappedPartitionTime]
    -- Combine all 5 sums into one
    simp only [← Finset.sum_add_distrib]
    -- Per-summand identity: rewrite unclamped→clamped, then algebra
    rw [show ∑ i : Fin (n + 1), _ = ∑ i : Fin (n + 1), (g (↑i + 1) - g ↑i) from
      Finset.sum_congr rfl fun i _ => by
        -- Step i: rewrite SI from unclamped to clamped f'
        have h_fprime : deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
            (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω) *
            (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
             X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) =
          deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x)
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
            (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
             X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) :=
          fprime_unclamped_clamped_si _ _ _
            (fun h => by rw [min_eq_left h])
            (fun h => by
              rw [min_eq_right (le_of_lt h),
                  show min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u = u from
                    min_eq_right (by
                      have : (↑(i : ℕ) + 1) * T / ↑(n + 1) =
                        ↑(i : ℕ) * T / ↑(n + 1) + T / ↑(n + 1) := by ring
                      linarith [div_nonneg hT.le (Nat.cast_nonneg (n + 1))]),
                  sub_self])
        rw [h_fprime, h_si_xd i]
        -- Step ii: expand f'*(dx-dd) in SI term to f'*dx - f'*dd, then linarith
        conv_lhs => arg 2; rw [mul_sub]
        -- Unfold g at the endpoints so linarith can see the atoms
        have hgi : g ↑i = f (min (↑↑i * T / ↑(n + 1)) u)
            (X.process (min (↑↑i * T / ↑(n + 1)) u) ω) := rfl
        have hgi1 : g (↑i + 1) = f (min ((↑↑i + 1) * T / ↑(n + 1)) u)
            (X.process (min ((↑↑i + 1) * T / ↑(n + 1)) u) ω) := by
          change f (min ((↑((i : ℕ) + 1) : ℝ) * T / ↑(n + 1)) u)
              (X.process (min ((↑((i : ℕ) + 1) : ℝ) * T / ↑(n + 1)) u) ω) = _
          simp only [Nat.cast_add, Nat.cast_one]
        linarith]
    exact h_tele
  -- Step D: Close h_ident via linarith
  -- E1 = ∫a - ∑S1, E2 = ∫b - ∑S2, E3 = ∫c - ∑S3 (by definition)
  -- h_rem: Rem = f_u - f_0 - ∫abc
  -- h_split: ∫abc = ∫a + ∫b + ∫c
  -- h_sum: ∑S1 + ∑S2 + ∑S3 + E4 + SI = f_u - f_0
  -- Goal: SI - Rem = E1 + E2 + E3 - E4
  simp only [itoTimeError, itoDriftError, itoQVError, cappedPartitionTime] at hE1_def hE2_def hE3_def
  linarith [hE1_def, hE2_def, hE3_def, h_rem, h_split, h_sum]

/-- If f = g + h pointwise a.e., then ∫f² ≤ 2∫g² + 2∫h²
    (from the pointwise inequality (a+b)² ≤ 2a²+2b²). -/
private lemma integral_sq_le_of_eq_add
    {f g h : Ω → ℝ}
    (hfgh : ∀ ω, f ω = g ω + h ω)
    (hg_sq : Integrable (fun ω => (g ω) ^ 2) μ)
    (hh_sq : Integrable (fun ω => (h ω) ^ 2) μ) :
    ∫ ω, (f ω) ^ 2 ∂μ ≤ 2 * ∫ ω, (g ω) ^ 2 ∂μ + 2 * ∫ ω, (h ω) ^ 2 ∂μ := by
  calc ∫ ω, (f ω) ^ 2 ∂μ
      = ∫ ω, (g ω + h ω) ^ 2 ∂μ := by
        congr 1; ext ω; rw [hfgh]
    _ ≤ ∫ ω, (2 * (g ω) ^ 2 + 2 * (h ω) ^ 2) ∂μ := by
        apply integral_mono_of_nonneg
        · exact ae_of_all μ (fun ω => by positivity)
        · exact (hg_sq.const_mul 2).add (hh_sq.const_mul 2)
        · exact ae_of_all μ (fun ω => by nlinarith [sq_nonneg (g ω - h ω)])
    _ = 2 * ∫ ω, (g ω) ^ 2 ∂μ + 2 * ∫ ω, (h ω) ^ 2 ∂μ := by
        rw [integral_add (hg_sq.const_mul 2) (hh_sq.const_mul 2),
            integral_const_mul, integral_const_mul]

set_option maxHeartbeats 3200000 in
/-- The SI-increment approximation converges to the Itô formula remainder in L².
    Error decomposition: M_n(u) - itoRemainderModel(u) consists of:
    1. [∫ ∂_t f ds - Σ time_terms] (time Riemann error)
    2. [∫ f'·μ ds - Σ f'·ΔD] (drift Riemann error)
    3. [∫ ½f''σ² ds - Σ ½f''·(ΔX)²] (weighted QV error)
    4. [-Σ Rᵢ] (Taylor remainders)

    **Proof**: `tendsto_of_subseq_tendsto` + `fatou_squeeze_tendsto_zero`.
    Extract QV-a.e.-convergent subsequence, show error² → 0 a.e. (from
    path continuity + joint continuity of derivatives + QV convergence),
    bound by integrable dominator, apply Fatou squeeze. -/
theorem si_increment_L2_convergence {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaRegularity X f)
    (T : ℝ) (hT : 0 < T)
    (hrem_int : Integrable (itoRemainderModel X f T) μ)
    (hrem_sq_int : Integrable (fun ω => (itoRemainderModel X f T ω)^2) μ) :
    Filter.Tendsto
      (fun n => ∫ ω, (siIncrementApprox X f T n T ω - itoRemainderModel X f T ω)^2 ∂μ)
      atTop (nhds 0) := by
  let u := T
  have hu : 0 ≤ u := by simpa [u] using hT.le
  have huT : u ≤ T := by simp [u]
  change Filter.Tendsto
    (fun n => ∫ ω, (siIncrementApprox X f T n u ω -
      itoRemainderModel X f u ω)^2 ∂μ) atTop (nhds 0)
  have hrem_int_u : Integrable (itoRemainderModel X f u) μ := by
    simpa [u] using hrem_int
  have hrem_sq_int_u : Integrable (fun ω => (itoRemainderModel X f u ω)^2) μ := by
    simpa [u] using hrem_sq_int
  let hf_t := H.time_differentiable
  let hf_x := H.space_contDiff
  let hdiff_bdd := H.diffusion_bounded
  let hdrift_bdd := H.drift_bounded
  let hf_x_bdd := H.space_deriv_bounded
  let hf_xx_bdd := H.space_second_deriv_bounded
  let hf_t_bdd := H.time_deriv_bounded
  let hf_t_cont := H.time_deriv_continuous
  let hf'_cont := H.space_deriv_continuous
  let hf''_cont := H.space_second_deriv_continuous
  -- Extract explicit bounds
  obtain ⟨Mσ, hMσ⟩ := hdiff_bdd
  obtain ⟨Mμ, hMμ⟩ := hdrift_bdd
  obtain ⟨Mf', hMf'⟩ := hf_x_bdd
  obtain ⟨Mf'', hMf''⟩ := hf_xx_bdd
  obtain ⟨Mft, hMft⟩ := hf_t_bdd
  -- Non-negativity of bounds
  have hMf''_nn : 0 ≤ Mf'' := by linarith [abs_nonneg (deriv (deriv (fun x => f 0 x)) 0), hMf'' 0 0]
  have hMft_nn : 0 ≤ Mft := by linarith [abs_nonneg (deriv (fun s => f s 0) 0), hMft 0 0]
  have hMf'_nn : 0 ≤ Mf' := by linarith [abs_nonneg (deriv (fun x => f 0 x) 0), hMf' 0 0]
  haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hMμ_nn : 0 ≤ Mμ := by
    have ω₀ : Ω := Classical.arbitrary Ω
    linarith [abs_nonneg (X.drift 0 ω₀), hMμ 0 ω₀]
  have hMσ_nn : 0 ≤ Mσ := by
    have ω₀ : Ω := Classical.arbitrary Ω
    linarith [abs_nonneg (X.diffusion 0 ω₀), hMσ 0 ω₀]
  have herror_int : ItoErrorIntegrability X f u :=
    itoErrorIntegrability_of_bounds X f u hu hf_t_cont hf'_cont hf''_cont
      hMμ hMσ hMf' hMf'' hMf'_nn hMf''_nn
  -- Step 1: Apply tendsto_of_subseq_tendsto
  apply tendsto_of_subseq_tendsto
  intro ns hns
  -- Step 2: QV L² convergence along ns
  have h_qv_L2_ns := (ito_process_discrete_qv_L2_convergence X hMμ hMσ T hT).comp hns
  -- Step 3: Extract an a.e.-convergent QV subsequence.
  obtain ⟨ms₁, hms₁, h_qv_ae₁⟩ := L2_to_ae_subseq h_qv_L2_ns
    (fun n => qv_diff_sq_integrable X hMμ hMσ T hT (ns n))
    (fun n => discrete_qv_aesm X T (ns n))
    (qv_aesm X T hT.le)
  -- Step 4: E3 weighted QV error converges in L².
  -- E3(n,ω) = ∫ (1/2)f''(s,X(s))σ² ds - Σ (1/2)f''(τᵢ,X(τᵢ))(ΔXᵢ)²
  -- Proved via: E3 = (Riemann error A) + (weighted QV discrepancy B)
  --   E[A²] → 0 by DCT (A bounded, A → 0 a.e. by UC of f'')
  --   E[B²] → 0 by conditional isometry (cross terms vanish) + drift bounds
  -- Decompose E3 = A + B where:
  --   A = ∫½f″σ²ds − Σ½f″ᵢ·QVᵢ  (Riemann error, bounded, → 0 a.e.)
  --   B = Σ½f″ᵢ·(QVᵢ − (ΔXᵢ)²)  (QV discrepancy, E[B²] ≤ C/n)
  -- Notation: τ_i = min(i·T/(n+1), u), QVᵢ = ∫_{τᵢ}^{τᵢ₊₁} σ²
  -- Define A(n) and B(n) and the bound constant
  set C_A := (1 : ℝ) / 2 * Mf'' * Mσ ^ 2 * u with hCA_def
  -- C_B bounds E[B²]: E[B²] ≤ C_B · T / (n+1)
  -- C_B = (3/4)·(Mf''²·8Mσ⁴·u + 4Mf''²Mμ²Mσ²·u·T + Mf''²Mμ⁴u²·T)
  set C_B := 3 / 4 * (Mf'' ^ 2 * 8 * Mσ ^ 4 * u +
    4 * Mf'' ^ 2 * Mμ ^ 2 * Mσ ^ 2 * u * T +
    Mf'' ^ 2 * Mμ ^ 4 * u ^ 2 * T) with hCB_def
  have hCA_nn : 0 ≤ C_A := by simp only [hCA_def]; positivity
  have hCB_nn : 0 ≤ C_B := by simp only [hCB_def]; positivity
  -- Shared infrastructure for E3 convergence (needed by h_A_L2 and later steps)
  have hIcc_finite : volume (Set.Icc (0 : ℝ) u) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  -- Integrability of the integrand s ↦ ½f''(s,X(s,ω))σ²(s,ω) on [0,u] (a.e. ω)
  have h_gω_int : ∀ᵐ ω ∂μ, IntegrableOn (fun s =>
      (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
      (X.diffusion s ω) ^ 2) (Set.Icc 0 u) volume := by
    filter_upwards [X.process_continuous] with ω hω
    have h_half_f'' : Continuous (fun s =>
        (1:ℝ)/2 * deriv (deriv (fun x => f s x)) (X.process s ω)) :=
      continuous_const.mul (hf''_cont.comp (continuous_id.prodMk hω))
    exact Integrable.mono'
      (show IntegrableOn (fun _ => 1/2 * Mf'' * Mσ ^ 2) _ _ from
        integrableOn_const hIcc_finite)
      (h_half_f''.aestronglyMeasurable.restrict.mul
        (X.diffusion_sq_time_integrable ω u hu).aestronglyMeasurable)
      (ae_of_all _ fun s => by
        have h_abs1 : |1/2 * deriv (deriv (fun x => f s x)) (X.process s ω)| =
            1/2 * |deriv (deriv (fun x => f s x)) (X.process s ω)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
        have h_abs2 : |(X.diffusion s ω) ^ 2| = (X.diffusion s ω) ^ 2 :=
          abs_of_nonneg (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, h_abs1, h_abs2]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hMf'' s _) (by norm_num))
          (sq_le_sq' (abs_le.mp (hMσ s ω)).1 (abs_le.mp (hMσ s ω)).2)
          (sq_nonneg _)
          (mul_nonneg (by norm_num) hMf''_nn))
  -- Bound: |A(n,ω)| ≤ Mf''·Mσ²·u by triangle inequality (works for ALL ω)
  -- Uses: if g not integrable, ∫g = 0 (Mathlib convention); |Σcᵢ| ≤ ½Mf''Mσ²u always
  have h_A_bdd : ∀ n (ω : Ω),
      |∫ s in Set.Icc 0 u,
          (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
          (X.diffusion s ω) ^ 2 ∂volume -
        ∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume)| ≤ Mf'' * Mσ ^ 2 * u := by
    intro n ω
    -- Triangle inequality: |a - b| ≤ ‖a‖ + ‖b‖
    have hIcc_vol : volume (Set.Icc (0 : ℝ) u) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    -- Bound 1: ‖∫g‖ ≤ ½Mf''Mσ²u (works even if not integrable)
    have h1 : ‖∫ s in Set.Icc 0 u,
        (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
        (X.diffusion s ω) ^ 2 ∂volume‖ ≤ 1 / 2 * Mf'' * Mσ ^ 2 * u := by
      have h_pw : ∀ s ∈ Set.Icc (0 : ℝ) u,
          ‖(1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
            (X.diffusion s ω) ^ 2‖ ≤ 1 / 2 * Mf'' * Mσ ^ 2 := by
        intro s _
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (sq_nonneg (X.diffusion s ω)),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hMf'' s _) (by norm_num))
          (sq_le_sq' (abs_le.mp (hMσ s ω)).1 (abs_le.mp (hMσ s ω)).2)
          (sq_nonneg _) (mul_nonneg (by norm_num) hMf''_nn)
      calc ‖∫ s in Set.Icc 0 u, _ ∂volume‖
          ≤ (1 / 2 * Mf'' * Mσ ^ 2) * volume.real (Set.Icc (0 : ℝ) u) :=
            norm_setIntegral_le_of_norm_le_const hIcc_vol h_pw
        _ = 1 / 2 * Mf'' * Mσ ^ 2 * u := by
            rw [Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ u - 0), sub_zero]
    -- Bound 2: ‖Σcᵢ‖ ≤ ½Mf''Mσ²u
    have h2 : ‖∑ i : Fin (n + 1),
        (1 : ℝ) / 2 * deriv (deriv (fun x =>
            f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
          (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
        (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          (X.diffusion s ω) ^ 2 ∂volume)‖ ≤
        1 / 2 * Mf'' * Mσ ^ 2 * u := by
      rw [Real.norm_eq_abs]
      calc |∑ i : Fin (n + 1), _|
          ≤ ∑ i : Fin (n + 1), |(1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
            (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
                (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
              (X.diffusion s ω) ^ 2 ∂volume)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (n + 1), (1 / 2 * Mf'' * Mσ ^ 2 *
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
              min (↑(i : ℕ) * T / ↑(n + 1)) u)) :=
          Finset.sum_le_sum fun i _ => by
            -- |½f''ᵢ · ∫σ²| ≤ ½Mf'' · Mσ² · Δτ
            obtain ⟨hτ_le, hτ_lo_nn, hτ_hi_le_u, _, hτ_sub⟩ :=
              capped_partition_cell_geometry hT hu (by omega) i
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            -- |∫σ²| = ∫σ² (non-negative integrand)
            have hσ_int_nn : 0 ≤ ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
                (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
                (X.diffusion s ω) ^ 2 ∂volume :=
              setIntegral_nonneg measurableSet_Icc fun s _ => sq_nonneg _
            rw [abs_of_nonneg hσ_int_nn]
            -- ∫σ² ≤ Mσ² · Δτ
            have hσ_int_bdd : ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
                (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
                (X.diffusion s ω) ^ 2 ∂volume ≤
                Mσ ^ 2 * (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
                  min (↑(i : ℕ) * T / ↑(n + 1)) u) := by
              have := norm_setIntegral_le_of_norm_le_const
                (show volume (Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
                    (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u)) < ⊤ from by
                  rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
                (fun s _ => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (X.diffusion s ω))]
                  exact sq_le_sq' (abs_le.mp (hMσ s ω)).1 (abs_le.mp (hMσ s ω)).2)
              rw [Measure.real, Real.volume_Icc,
                  ENNReal.toReal_ofReal (sub_nonneg.mpr hτ_le)] at this
              rwa [Real.norm_eq_abs, abs_of_nonneg hσ_int_nn] at this
            -- |f''ᵢ| ≤ Mf''
            calc 1 / 2 * |deriv (deriv (fun x =>
                    f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
                  (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)| *
                  (∫ s in Set.Icc _ _, (X.diffusion s ω) ^ 2 ∂volume)
                ≤ 1 / 2 * Mf'' * (Mσ ^ 2 * (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
                    min (↑(i : ℕ) * T / ↑(n + 1)) u)) := by
                  apply mul_le_mul
                  · exact mul_le_mul_of_nonneg_left (hMf'' _ _) (by norm_num)
                  · exact hσ_int_bdd
                  · exact hσ_int_nn
                  · exact mul_nonneg (by norm_num) hMf''_nn
              _ = 1 / 2 * Mf'' * Mσ ^ 2 * (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
                  min (↑(i : ℕ) * T / ↑(n + 1)) u) := by ring
        _ = 1 / 2 * Mf'' * Mσ ^ 2 * u := by
            rw [← Finset.mul_sum]
            exact congrArg (1 / 2 * Mf'' * Mσ ^ 2 * ·)
              (sum_capped_partition_widths hT hu huT)
    -- Combine: |a - b| ≤ ‖a‖ + ‖b‖ ≤ Mf''Mσ²u
    calc |∫ s in Set.Icc 0 u, _ ∂volume - ∑ i : Fin (n + 1), _|
        ≤ ‖∫ s in Set.Icc 0 u, _ ∂volume‖ + ‖∑ i : Fin (n + 1), _‖ := by
          rw [← Real.norm_eq_abs]; exact norm_sub_le _ _
      _ ≤ 1 / 2 * Mf'' * Mσ ^ 2 * u + 1 / 2 * Mf'' * Mσ ^ 2 * u :=
          add_le_add h1 h2
      _ = Mf'' * Mσ ^ 2 * u := by ring
  -- Measurability: process at each fixed time is measurable w.r.t. ambient σ-algebra
  have h_proc_meas : ∀ t, Measurable (X.process t) :=
    fun t => (X.process_adapted t).mono (F.le_ambient t) le_rfl
  -- Each Riemann sum Sₙ(ω) = Σ ½f″(τᵢ,X(τᵢ,ω))·∫σ² is StronglyMeasurable in ω
  have h_sum_sm : ∀ n, StronglyMeasurable (fun ω =>
      ∑ i : Fin (n + 1),
        (1 : ℝ) / 2 * deriv (deriv (fun x =>
            f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
          (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
        (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          (X.diffusion s ω) ^ 2 ∂volume)) := by
    intro n; apply Measurable.stronglyMeasurable; apply Finset.measurable_sum; intro i _
    apply Measurable.mul
    · -- ½ * f″(τᵢ,X(τᵢ,ω)): continuous f″ composed with adapted process
      exact measurable_const.mul
        ((contDiff_two_snd_deriv_continuous (hf_x _)).measurable.comp (h_proc_meas _))
    · -- ∫σ²: jointly measurable diffusion via integral_prod_left'
      exact ((X.diffusion_jointly_measurable.pow_const 2).stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Set.Icc _ _))).measurable
  -- A(n,ω) → 0 for a.e. ω (UC of f″ on compact path range)
  have h_A_ptwise_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n =>
      ∫ s in Set.Icc 0 u,
        (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
        (X.diffusion s ω) ^ 2 ∂volume -
      ∑ i : Fin (n + 1),
        (1 : ℝ) / 2 * deriv (deriv (fun x =>
            f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
          (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
        (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          (X.diffusion s ω) ^ 2 ∂volume))
      atTop (nhds 0) := by
    filter_upwards [X.process_continuous, h_gω_int] with ω hcont h_gω_int_ω
    rw [Metric.tendsto_atTop]; intro ε hε
    -- UC of X on [0,u]
    have hXω_uc : UniformContinuousOn (fun s => X.process s ω) (Set.Icc 0 u) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hcont.continuousOn.mono (Set.Icc_subset_Icc_right huT))
    -- Path range bound R
    obtain ⟨R, hR_pos, hR⟩ := exists_pos_abs_bound_on_Icc
      (hcont.continuousOn.mono (Set.Icc_subset_Icc_right huT))
    -- Compact K and UC of f'' on K
    set K := Set.Icc (0 : ℝ) u ×ˢ Metric.closedBall (0 : ℝ) R
    have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R)
    have hf''_uc : UniformContinuousOn
        (fun p : ℝ × ℝ => deriv (deriv (fun x => f p.1 x)) p.2) K :=
      hK_cpt.uniformContinuousOn_of_continuous hf''_cont.continuousOn
    -- Choose η from ε
    set η := 2 * ε / (Mσ ^ 2 * u + 1) with hη_def
    have h_denom_pos : 0 < Mσ ^ 2 * u + 1 := by positivity
    have hη_pos : 0 < η := div_pos (mul_pos two_pos hε) h_denom_pos
    obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ :=
      (Metric.uniformContinuousOn_iff.mp hf''_uc) η hη_pos
    -- Get δ_X from UC of X for δ_f/2
    obtain ⟨δ_X, hδ_X_pos, hδ_X⟩ :=
      (Metric.uniformContinuousOn_iff.mp hXω_uc) (δ_f / 2) (by positivity)
    -- Find N from mesh → 0: T/(N+1) < min(δ_X, δ_f/2)
    have h_mesh_tend : Filter.Tendsto (fun n : ℕ => T / ((n : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun _ : ℕ => T) atTop (nhds T) := tendsto_const_nhds
      have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h3 := Filter.Tendsto.mul h1 h2
      simp only [mul_zero] at h3
      exact h3.congr fun n => by simp [mul_comm T, div_eq_mul_inv]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_mesh_tend)
      (min δ_X (δ_f / 2)) (lt_min hδ_X_pos (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    -- For n ≥ N, mesh = T/(n+1) < min(δ_X, δ_f/2)
    have hmesh : T / (↑n + 1) < min δ_X (δ_f / 2) := by
      have := hN n hn; rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg hT.le (by positivity))] at this
    -- Apply partition_error_bound with C = η/2 · Mσ²
    have h_peb := partition_error_bound (n := n)
      (c := fun i => (1 : ℝ) / 2 * deriv (deriv (fun x =>
          f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
        (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
        (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          (X.diffusion s ω) ^ 2 ∂volume))
      h_gω_int_ω (by positivity : 0 ≤ η / 2 * Mσ ^ 2)
      hT hu huT (fun i => by
      -- Per-interval: |∫(½(f''(s)-f''ᵢ))σ²| ≤ η/2·Mσ²·Δτ
      -- Beta-reduce (fun i => ...) i in the goal
      simp only []
      -- Interval setup
      obtain ⟨hτ_le, hτ_lo_nn, hτ_hi_le_u, hwidth, hτ_sub⟩ :=
        capped_partition_cell_geometry hT hu (by omega) i
      -- Abbreviate f''ᵢ value
      set f''_val := deriv (deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
        (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)
      -- Factor constant: ½f''ᵢ * ∫σ² = ∫ ½f''ᵢ * σ²
      rw [show (1 : ℝ) / 2 * f''_val * (∫ s in Set.Icc
          (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          (X.diffusion s ω) ^ 2 ∂volume) =
          ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          (1 : ℝ) / 2 * f''_val * (X.diffusion s ω) ^ 2 ∂volume from
        (integral_const_mul ((1 : ℝ) / 2 * f''_val) _).symm]
      -- Integrability on sub-interval
      have hg_sub : IntegrableOn (fun s =>
          (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
          (X.diffusion s ω) ^ 2)
          (Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u)) volume :=
        h_gω_int_ω.mono_set hτ_sub
      have hh_sub : IntegrableOn (fun s =>
          (1 : ℝ) / 2 * f''_val * (X.diffusion s ω) ^ 2)
          (Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u)) volume :=
        ((X.diffusion_sq_time_integrable ω u hu).mono_set hτ_sub).const_mul
          ((1 : ℝ) / 2 * f''_val)
      -- ∫g - ∫h = ∫(g-h)
      rw [(integral_sub hg_sub hh_sub).symm]
      -- Pointwise bound: ‖g(s) - h(s)‖ ≤ η/2 * Mσ²
      have hpw : ∀ s ∈ Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          ‖(1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
            (X.diffusion s ω) ^ 2 -
           (1 : ℝ) / 2 * f''_val * (X.diffusion s ω) ^ 2‖ ≤
          η / 2 * Mσ ^ 2 := by
        intro s hs
        rw [show (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
            (X.diffusion s ω) ^ 2 -
           (1 : ℝ) / 2 * f''_val * (X.diffusion s ω) ^ 2 =
            (1 : ℝ) / 2 *
            (deriv (deriv (fun x => f s x)) (X.process s ω) - f''_val) *
            (X.diffusion s ω) ^ 2 from by ring]
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (sq_nonneg (X.diffusion s ω)),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hs_mem : s ∈ Set.Icc 0 u := hτ_sub hs
        have hτ_mem : min (↑(i : ℕ) * T / ↑(n + 1)) u ∈ Set.Icc (0 : ℝ) u :=
          ⟨hτ_lo_nn, hτ_le.trans hτ_hi_le_u⟩
        -- Normalize Nat.cast: ↑(n+1) = ↑n + 1 for linarith compatibility
        have hmesh_X : T / ↑(n + 1) < δ_X := by
          rw [show (↑(n + 1) : ℝ) = ↑n + 1 from by push_cast; ring]
          exact (lt_min_iff.mp hmesh).1
        have hmesh_f : T / ↑(n + 1) < δ_f / 2 := by
          rw [show (↑(n + 1) : ℝ) = ↑n + 1 from by push_cast; ring]
          exact (lt_min_iff.mp hmesh).2
        -- Time distance: |s - τᵢ| < δ_f/2
        have hdist_time : dist s (min (↑(i : ℕ) * T / ↑(n + 1)) u) <
            δ_f / 2 := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2, hwidth, hmesh_f]
        -- Space distance: |X(s) - X(τᵢ)| < δ_f/2
        have hdist_X : dist (X.process s ω)
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) < δ_f / 2 := by
          apply hδ_X s hs_mem _ hτ_mem
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2, hwidth, hmesh_X]
        -- K membership
        have h1 : (s, X.process s ω) ∈ K :=
          ⟨hs_mem, Metric.mem_closedBall.mpr (by
            rw [dist_zero_right, Real.norm_eq_abs]; exact hR s hs_mem)⟩
        have h2 : (min (↑(i : ℕ) * T / ↑(n + 1)) u,
            X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ∈ K :=
          ⟨hτ_mem, Metric.mem_closedBall.mpr (by
            rw [dist_zero_right, Real.norm_eq_abs]; exact hR _ hτ_mem)⟩
        -- Product distance < δ_f
        have hdist_prod : dist (s, X.process s ω)
            (min (↑(i : ℕ) * T / ↑(n + 1)) u,
             X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) < δ_f := by
          simp only [Prod.dist_eq]
          exact max_lt (by linarith [hdist_time]) (by linarith [hdist_X])
        -- UC of f'' gives |f''(s,X(s)) - f''ᵢ| < η
        have huc := hδ_f _ h1 _ h2 hdist_prod
        rw [Real.dist_eq] at huc
        -- Final: ½ * |f''-f''ᵢ| * σ² ≤ ½ * η * Mσ² = η/2 * Mσ²
        calc 1 / 2 * |deriv (deriv (fun x => f s x)) (X.process s ω) - f''_val| *
            (X.diffusion s ω) ^ 2
            ≤ 1 / 2 * η * Mσ ^ 2 := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left (le_of_lt huc) (by norm_num)
              · exact sq_le_sq' (abs_le.mp (hMσ s ω)).1 (abs_le.mp (hMσ s ω)).2
              · exact sq_nonneg _
              · exact mul_nonneg (by norm_num) hη_pos.le
          _ = η / 2 * Mσ ^ 2 := by ring
      -- |∫(g-h)| ≤ (η/2·Mσ²) · Δτ
      calc |∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            ((1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
              (X.diffusion s ω) ^ 2 -
             (1 : ℝ) / 2 * f''_val * (X.diffusion s ω) ^ 2) ∂volume|
          ≤ (η / 2 * Mσ ^ 2) * volume.real (Set.Icc
              (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u)) := by
            rw [← Real.norm_eq_abs]
            exact norm_setIntegral_le_of_norm_le_const
              (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hpw
        _ = (η / 2 * Mσ ^ 2) * (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
            min (↑(i : ℕ) * T / ↑(n + 1)) u) := by
            rw [Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hτ_le)])
    calc |_| ≤ η / 2 * Mσ ^ 2 * u := h_peb
      _ < ε := by
          have h1 : η / 2 * Mσ ^ 2 * u < η / 2 * (Mσ ^ 2 * u + 1) := by nlinarith [hη_pos]
          have h2 : η / 2 * (Mσ ^ 2 * u + 1) = ε := by
            rw [hη_def]; field_simp
          linarith
  -- Integral ω ↦ ∫½f″σ² is AEStronglyMeasurable (a.e. limit of SM Riemann sums)
  have h_int_aesm : AEStronglyMeasurable (fun ω => ∫ s in Set.Icc 0 u,
      (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
      (X.diffusion s ω) ^ 2 ∂volume) μ :=
    aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n ω => ∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume))
      (fun n => (h_sum_sm n).aestronglyMeasurable)
      (by -- S_n → integral a.e. (since A = integral - S_n → 0 a.e.)
        filter_upwards [h_A_ptwise_ae] with ω hω
        have := (tendsto_const_nhds (x := ∫ s in Set.Icc 0 u,
            (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
            (X.diffusion s ω) ^ 2 ∂volume)).sub hω
        simp only [sub_zero] at this
        exact this.congr fun n => by ring)
  -- A(n)² is Integrable for all n (bounded + AEStronglyMeasurable)
  have h_A_sq_int : ∀ n, Integrable (fun ω =>
      (∫ s in Set.Icc 0 u,
          (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
          (X.diffusion s ω) ^ 2 ∂volume -
        ∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume)) ^ 2) μ := fun n =>
    (integrable_const ((Mf'' * Mσ ^ 2 * u) ^ 2)).mono'
      ((h_int_aesm.sub (h_sum_sm n).aestronglyMeasurable).pow 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := h_A_bdd n ω
        exact sq_le_sq' (neg_le_of_abs_le h) (abs_le.mp h).2)
  -- Step 1: Riemann error A → 0 in L² (by DCT with constant dominator)
  have h_A_L2 : Filter.Tendsto (fun n =>
      ∫ ω, (∫ s in Set.Icc 0 u,
          (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
          (X.diffusion s ω) ^ 2 ∂volume -
        ∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume)) ^ 2 ∂μ)
      atTop (nhds 0) := by
    -- Fatou squeeze with constant dominator (Mf''·Mσ²·u)²
    -- |A(n,ω)| ≤ Mf''·Mσ²·u and A(n,ω) → 0 a.e. by UC of f'' on compact path range
    -- Apply fatou_squeeze_tendsto_zero
    refine fatou_squeeze_tendsto_zero
      (g := fun _ _ => (Mf'' * Mσ ^ 2 * u) ^ 2)
      (G := fun _ => (Mf'' * Mσ ^ 2 * u) ^ 2)
      (fun n ω => sq_nonneg _) (fun n ω => ?_) ?_
      (ae_of_all _ fun _ => tendsto_const_nhds) (fun n => h_A_sq_int n)
      (fun _ => integrable_const _) (integrable_const _) tendsto_const_nhds
    · -- A²(n,ω) ≤ (Mf''Mσ²u)²
      have h := h_A_bdd n ω
      exact sq_le_sq' (neg_le_of_abs_le h) (abs_le.mp h).2
    · -- A² → 0 a.e. (from h_A_ptwise_ae)
      filter_upwards [h_A_ptwise_ae] with ω hω
      have := hω.pow 2; simpa [zero_pow] using this
  -- Step 2: the weighted QV estimate supplies both B² integrability and its bound.
  have h_B_estimate : ∀ n : ℕ,
      Integrable (fun ω => (∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          ((∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume) -
           (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
            X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2)) ^ 2) μ ∧
      ∫ ω, (∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          ((∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume) -
           (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
            X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2)) ^ 2 ∂μ ≤
      C_B * T / ↑(n + 1) := by
    intro n
    have h := weighted_capped_qv_L2_estimate X hMμ hMσ T u hT hu huT n
      (fun i ω => (1 : ℝ) / 2 * deriv (deriv (fun x =>
          f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
        (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω))
      (C_w := Mf'' / 2) (div_nonneg hMf''_nn (by norm_num))
      (fun i ω => by
        rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1/2 from by norm_num)]
        calc 1 / 2 * |deriv (deriv (fun x => f _ x)) (X.process _ ω)|
            ≤ 1 / 2 * Mf'' :=
              mul_le_mul_of_nonneg_left (hMf'' _ _) (by norm_num)
          _ = Mf'' / 2 := by ring)
      (fun i => measurable_const.mul
        ((contDiff_two_snd_deriv_continuous (hf_x _)).measurable.comp
          (X.process_adapted _)))
    -- Algebraic identity: 3·((Mf''/2)²·8Mσ⁴u + ...) = C_B
    have h_eq : 3 * ((Mf'' / 2) ^ 2 * 8 * Mσ ^ 4 * u +
        4 * (Mf'' / 2) ^ 2 * Mμ ^ 2 * Mσ ^ 2 * u * T +
        (Mf'' / 2) ^ 2 * Mμ ^ 4 * u ^ 2 * T) * T / ↑(n + 1) =
        C_B * T / ↑(n + 1) := by rw [hCB_def]; ring
    exact ⟨h.1, h_eq ▸ h.2⟩
  have h_B_sq_int := fun n => (h_B_estimate n).1
  have h_B_bound := fun n => (h_B_estimate n).2
  -- Step 3: B L² convergence from quantitative bound
  have h_B_L2 : Filter.Tendsto (fun n =>
      ∫ ω, (∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          ((∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume) -
           (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
            X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2)) ^ 2 ∂μ)
      atTop (nhds 0) := by
    apply squeeze_zero
    · intro n; exact integral_nonneg fun ω => sq_nonneg _
    · exact h_B_bound
    · rw [show (0 : ℝ) = C_B * T * 0 from by ring]
      exact (tendsto_const_nhds (x := C_B * T)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by
          rw [Nat.cast_succ]; ring)
  -- Measurability of sum with ΔX² (process increments, not QV)
  have h_sum_ΔX_sm : ∀ n, StronglyMeasurable (fun ω =>
      ∑ i : Fin (n + 1),
        (1 : ℝ) / 2 * deriv (deriv (fun x =>
            f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
          (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
        (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
         X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) := by
    intro n; apply Measurable.stronglyMeasurable; apply Finset.measurable_sum; intro i _
    apply Measurable.mul
    · exact measurable_const.mul
        ((contDiff_two_snd_deriv_continuous (hf_x _)).measurable.comp (h_proc_meas _))
    · exact ((h_proc_meas _).sub (h_proc_meas _)).pow_const 2
  -- E3 is AEStronglyMeasurable (integral - sum with ΔX²)
  have h_E3_aesm : ∀ n, AEStronglyMeasurable (fun ω =>
      ∫ s in Set.Icc 0 u,
          (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
          (X.diffusion s ω) ^ 2 ∂volume -
        ∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
           X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) μ :=
    fun n => h_int_aesm.sub (h_sum_ΔX_sm n).aestronglyMeasurable
  -- E3² integrability follows directly from E3 = A + B.
  have h_E3_sq_int : ∀ n, Integrable (fun ω =>
      (∫ s in Set.Icc 0 u,
          (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
          (X.diffusion s ω) ^ 2 ∂volume -
        ∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
           X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) ^ 2) μ := by
    intro n
    refine (((h_A_sq_int n).const_mul 2).add
      ((h_B_sq_int n).const_mul 2)).mono' ((h_E3_aesm n).pow 2) ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h_eq :
        (∫ s in Set.Icc 0 u,
            (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
            (X.diffusion s ω) ^ 2 ∂volume -
          ∑ i : Fin (n + 1),
            (1 : ℝ) / 2 * deriv (deriv (fun x =>
                f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
              (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
            (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
             X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) =
        (∫ s in Set.Icc 0 u,
            (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
            (X.diffusion s ω) ^ 2 ∂volume -
          ∑ i : Fin (n + 1),
            (1 : ℝ) / 2 * deriv (deriv (fun x =>
                f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
              (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
            (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
                (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
              (X.diffusion s ω) ^ 2 ∂volume)) +
        (∑ i : Fin (n + 1),
            (1 : ℝ) / 2 * deriv (deriv (fun x =>
                f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
              (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
            ((∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
                (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
              (X.diffusion s ω) ^ 2 ∂volume) -
             (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
              X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2)) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      ring
    rw [h_eq]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg
      ((∫ s in Set.Icc 0 u,
          (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
          (X.diffusion s ω) ^ 2 ∂volume -
        ∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume)) -
       ∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          ((∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume) -
           (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
            X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2))]
  -- Step 4: E[E3²] ≤ 2E[A²] + 2E[B²] from E3 = A + B, (a+b)² ≤ 2a²+2b²
  have h_le : ∀ n : ℕ, ∫ ω, (∫ s in Set.Icc 0 u,
        (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
        (X.diffusion s ω) ^ 2 ∂volume -
      ∑ i : Fin (n + 1),
        (1 : ℝ) / 2 * deriv (deriv (fun x =>
            f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
          (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
        (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
         X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) ^ 2 ∂μ ≤
    2 * ∫ ω, (∫ s in Set.Icc 0 u,
          (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
          (X.diffusion s ω) ^ 2 ∂volume -
        ∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume)) ^ 2 ∂μ +
    2 * ∫ ω, (∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          ((∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            (X.diffusion s ω) ^ 2 ∂volume) -
           (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
            X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2)) ^ 2 ∂μ := by
    intro n
    apply integral_sq_le_of_eq_add
    · -- E3(ω) = A(ω) + B(ω) by adding/subtracting Σ wᵢ · QVᵢ
      intro ω
      -- mul_sub rewrites w*(QV-ΔX²) → w*QV - w*ΔX², then sum_sub_distrib
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; linarith
    · -- A² integrable: |A| ≤ Mf''·Mσ²·u (bounded), hence A² bounded on prob space
      exact h_A_sq_int n
    · -- B² integrable: B is finite sum of L² terms
      exact h_B_sq_int n
  -- Step 5: Combine
  have h_upper : Filter.Tendsto (fun n =>
      2 * ∫ ω, (∫ s in Set.Icc 0 u,
            (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
            (X.diffusion s ω) ^ 2 ∂volume -
          ∑ i : Fin (n + 1),
            (1 : ℝ) / 2 * deriv (deriv (fun x =>
                f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
              (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
            (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
                (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
              (X.diffusion s ω) ^ 2 ∂volume)) ^ 2 ∂μ +
      2 * ∫ ω, (∑ i : Fin (n + 1),
            (1 : ℝ) / 2 * deriv (deriv (fun x =>
                f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
              (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
            ((∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
                (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
              (X.diffusion s ω) ^ 2 ∂volume) -
             (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
              X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2)) ^ 2 ∂μ)
      atTop (nhds 0) := by
    have := (h_A_L2.const_mul 2).add (h_B_L2.const_mul 2)
    rwa [mul_zero, zero_add] at this
  have h_E3_L2 : Filter.Tendsto (fun n =>
      ∫ ω, (∫ s in Set.Icc 0 u,
          (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
          (X.diffusion s ω) ^ 2 ∂volume -
        ∑ i : Fin (n + 1),
          (1 : ℝ) / 2 * deriv (deriv (fun x =>
              f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
          (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
           X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) ^ 2 ∂μ)
      atTop (nhds 0) := by
    exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) h_le h_upper
  -- Extract an a.e.-convergent subsequence for E3 and compose it with the QV
  -- subsequence. At terminal time no second capped-QV extraction is needed.
  obtain ⟨ms₂, hms₂, h_E3_ae_raw⟩ := L2_zero_ae_subseq
    (h_E3_L2.comp (hns.comp hms₁.tendsto_atTop))
    (fun k => h_E3_sq_int (ns (ms₁ k)))
    (fun k => h_E3_aesm (ns (ms₁ k)))
  let ms := fun k => ms₁ (ms₂ k)
  have hms : StrictMono ms := hms₁.comp hms₂
  have h_qv_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun k =>
      ∑ i : Fin (ns (ms k) + 1),
        (X.process ((↑(i : ℕ) + 1) * T / ↑(ns (ms k) + 1)) ω -
         X.process (↑(i : ℕ) * T / ↑(ns (ms k) + 1)) ω) ^ 2)
      atTop (nhds (X.quadraticVariation T ω)) := by
    filter_upwards [h_qv_ae₁] with ω hω
    exact hω.comp hms₂.tendsto_atTop
  have h_qv_L2_nsms := h_qv_L2_ns.comp hms.tendsto_atTop
  have h_width : Filter.Tendsto (fun k => T / ↑(ns (ms k) + 1))
      atTop (nhds 0) := by
    have h_nat : Filter.Tendsto (fun k => ns (ms k) + 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp
        (hns.comp hms.tendsto_atTop) b
      exact ⟨N, fun k hk => le_trans (hN k hk) (Nat.le_add_right _ 1)⟩
    exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp h_nat)
  have h_taylor_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun k =>
      itoTaylorError X f T (ns (ms k)) u ω) atTop (nhds 0) := by
    have h_sq := taylor_remainders_ae_tendsto_zero X f hf_x hMf''
      hf''_cont T hT (fun k => ns (ms k))
      (hns.comp hms.tendsto_atTop) h_qv_ae
    filter_upwards [h_sq] with ω hω
    apply tendsto_zero_of_sq
    simpa only [itoTaylorError, u,
      cappedPartitionTime_terminal_left T hT.le,
      cappedPartitionTime_terminal_right T hT.le,
      Nat.cast_add, Nat.cast_one] using hω
  refine ⟨ms, ?_⟩
  set C_det : ℝ := 4 * (2 * Mft * T) ^ 2 + 4 * (2 * Mf' * Mμ * T) ^ 2 +
    2 * Mf'' ^ 2 * (Mσ ^ 2 * T) ^ 2
  set C_rand : ℝ := 4 * (Mf'' ^ 2 / 2 + 4 * Mf'' ^ 2)
  apply fatou_squeeze_tendsto_zero_ae
    (g := fun k ω => C_det + 2 * C_rand *
      (∑ i : Fin (ns (ms k) + 1),
        (X.process ((↑(i : ℕ) + 1) * T / ↑(ns (ms k) + 1)) ω -
         X.process (↑(i : ℕ) * T / ↑(ns (ms k) + 1)) ω) ^ 2 -
       X.quadraticVariation T ω) ^ 2 +
      2 * C_rand * (X.quadraticVariation T ω) ^ 2)
    (G := fun ω => C_det + 2 * C_rand * (X.quadraticVariation T ω) ^ 2)
  · intro k ω
    exact sq_nonneg _
  · intro k ω
    exact add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (sq_nonneg _)))
      (mul_nonneg (by positivity) (sq_nonneg _))
  · rw [ae_all_iff]
    intro k
    have h_decomp :=
      ito_error_decomposition X f hf_x T hT (ns (ms k)) u hu huT herror_int
    filter_upwards [h_decomp] with ω hω
    set n_k := ns (ms k)
    set Sk_cap := ∑ i : Fin (n_k + 1),
      (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω -
       X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) ^ 2
    set Sk_unc := ∑ i : Fin (n_k + 1),
      (X.process ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) ω -
       X.process (↑(i : ℕ) * T / ↑(n_k + 1)) ω) ^ 2
    set QV := X.quadraticVariation T ω
    -- Step A: 4*(E1²+E2²+E3²+E4²) ≤ C_det + 18·Mf''²·Sk_cap²
    -- This uses: |E1| ≤ 2Mft·T, |E2| ≤ 2Mf'·Mμ·T,
    --            |E3| ≤ ½Mf''·(Mσ²·T+Sk_cap), |E4| ≤ 2Mf''·Sk_cap
    have hA : 4 * ((itoTimeError X f T n_k u ω) ^ 2 +
          (itoDriftError X f T n_k u ω) ^ 2 +
          (itoQVError X f T n_k u ω) ^ 2 +
          (itoTaylorError X f T n_k u ω) ^ 2) ≤
        C_det + 18 * Mf'' ^ 2 * Sk_cap ^ 2 := by
      -- Name the 4 error terms for clarity
      set E1 := itoTimeError X f T n_k u ω
      set E2 := itoDriftError X f T n_k u ω
      set E3 := itoQVError X f T n_k u ω
      set E4 := itoTaylorError X f T n_k u ω
      -- Absolute value bounds on each error term
      -- E1: time Riemann error |∫∂_tf - Σ Δf| ≤ |∫∂_tf| + |Σ Δf| ≤ Mft·T + Mft·T
      have hE1_abs : |E1| ≤ 2 * Mft * T := by
        -- Triangle: |int - sum| ≤ |int| + |sum|
        have h_tri : |E1| ≤
            |∫ s in Set.Icc 0 u,
              deriv (fun t => f t (X.process s ω)) s ∂volume| +
            |∑ i : Fin (n_k + 1),
              (f (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u)
                (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω) -
               f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
                (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω))| := by
          simp only [E1, itoTimeError, cappedPartitionTime, ← Real.norm_eq_abs]
          exact norm_sub_le _ _
        -- Integral bound: |∫ ∂_tf| ≤ Mft · T
        have h_int : |∫ s in Set.Icc 0 u,
            deriv (fun t => f t (X.process s ω)) s ∂volume| ≤ Mft * T := by
          rw [← Real.norm_eq_abs]
          exact integral_abs_le_of_bdd _ Mft hMft_nn
            (fun s => by rw [Real.norm_eq_abs]; exact hMft s _) u T hu huT
        -- Sum bound: |Σ Δf| ≤ Mft · T via MVT + mesh
        have h_sum : |∑ i : Fin (n_k + 1),
            (f (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u)
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω) -
             f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω))| ≤
            Mft * T := by
          have hN : (0 : ℝ) < ↑(n_k + 1) := Nat.cast_pos.mpr (Nat.succ_pos _)
          -- Each |Δf_i| ≤ Mft * T/(n+1) by MVT + mesh bound
          calc |∑ i : Fin (n_k + 1), _|
              ≤ ∑ i : Fin (n_k + 1),
                |f (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u)
                  (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω) -
                 f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
                  (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin (n_k + 1), Mft * (T / ↑(n_k + 1)) :=
                Finset.sum_le_sum fun i _ => by
                  -- MVT: |f(a,y) - f(b,y)| ≤ Mft * |a - b|
                  have h_mvt := time_lipschitz hf_t hMft
                    (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u)
                    (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
                    (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω)
                  -- Mesh: |t_{i+1}' - t_i'| ≤ T/(n+1)
                  obtain ⟨hτ_le, _, _, hwidth, _⟩ :=
                    capped_partition_cell_geometry hT hu (by omega) i
                  have h_mesh : |min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u -
                      min (↑(i : ℕ) * T / ↑(n_k + 1)) u| ≤ T / ↑(n_k + 1) := by
                    rw [abs_of_nonneg (sub_nonneg.mpr hτ_le)]
                    exact hwidth
                  calc |f _ _ - f _ _| ≤ Mft * |_ - _| := h_mvt
                    _ ≤ Mft * (T / ↑(n_k + 1)) :=
                        mul_le_mul_of_nonneg_left h_mesh hMft_nn
            _ = ↑(n_k + 1) * (Mft * (T / ↑(n_k + 1))) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            _ = Mft * T := by field_simp
        linarith
      -- E2: drift Riemann error |∫f'μ - Σ f'·∫μ| ≤ Mf'·Mμ·T + Mf'·Mμ·T
      have hE2_abs : |E2| ≤ 2 * Mf' * Mμ * T := by
        -- Triangle: |int - sum| ≤ |int| + |sum|
        have h_tri : |E2| ≤
            |∫ s in Set.Icc 0 u,
              deriv (fun x => f s x) (X.process s ω) * X.drift s ω ∂volume| +
            |∑ i : Fin (n_k + 1),
              deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) x)
                (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) *
              (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
                  (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u),
                X.drift s ω ∂volume)| := by
          simp only [E2, itoDriftError, cappedPartitionTime, ← Real.norm_eq_abs]
          exact norm_sub_le _ _
        -- Integral bound: |∫ f'·μ| ≤ Mf'·Mμ·T
        have h_int : |∫ s in Set.Icc 0 u,
            deriv (fun x => f s x) (X.process s ω) * X.drift s ω ∂volume| ≤
            Mf' * Mμ * T := by
          rw [← Real.norm_eq_abs]
          exact integral_abs_le_of_bdd _ (Mf' * Mμ) (by positivity)
            (fun s => by
              rw [Real.norm_eq_abs]
              calc |deriv (fun x => f s x) (X.process s ω) * X.drift s ω|
                  ≤ |deriv (fun x => f s x) (X.process s ω)| * |X.drift s ω| := (abs_mul _ _).le
                _ ≤ Mf' * Mμ := mul_le_mul (hMf' s _) (hMμ s ω)
                    (abs_nonneg _) hMf'_nn) u T hu huT
        -- Sum bound: |Σ f'·∫μ| ≤ Mf'·Mμ·T via mesh bound
        have h_sum : |∑ i : Fin (n_k + 1),
            deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) x)
              (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) *
            (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
                (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u),
              X.drift s ω ∂volume)| ≤ Mf' * Mμ * T := by
          have hN : (0 : ℝ) < ↑(n_k + 1) := Nat.cast_pos.mpr (Nat.succ_pos _)
          calc |∑ i : Fin (n_k + 1), _|
              ≤ ∑ i : Fin (n_k + 1), |deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) x)
                  (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) *
                (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
                    (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u),
                  X.drift s ω ∂volume)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin (n_k + 1), Mf' * Mμ * (T / ↑(n_k + 1)) :=
                Finset.sum_le_sum fun i _ => by
                  -- |f'| ≤ Mf', |∫μ| ≤ Mμ·mesh
                  have h_f' := hMf' (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
                    (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω)
                  -- mesh bound on sub-interval length
                  obtain ⟨hτ_le, _, _, h_mesh_le, _⟩ :=
                    capped_partition_cell_geometry hT hu (by omega) i
                  have h_mesh_nn : 0 ≤ min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u -
                      min (↑(i : ℕ) * T / ↑(n_k + 1)) u :=
                    sub_nonneg.mpr hτ_le
                  -- bound on integral: |∫ μ| ≤ Mμ * mesh
                  have h_int_mu : |∫ s in Set.Icc
                      (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
                      (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u),
                      X.drift s ω ∂volume| ≤ Mμ * (T / ↑(n_k + 1)) := by
                    rw [← Real.norm_eq_abs]
                    calc ‖∫ s in Set.Icc _ _, X.drift s ω ∂volume‖
                        ≤ Mμ * (volume (Set.Icc
                          (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
                          (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u))).toReal :=
                          norm_setIntegral_le_of_norm_le_const
                            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
                            (fun s _ => by rw [Real.norm_eq_abs]; exact hMμ s ω)
                      _ ≤ Mμ * (T / ↑(n_k + 1)) := by
                          rw [Real.volume_Icc, ENNReal.toReal_ofReal h_mesh_nn]
                          exact mul_le_mul_of_nonneg_left h_mesh_le hMμ_nn
                  calc |_ * _| ≤ |_| * |_| := (abs_mul _ _).le
                    _ ≤ Mf' * (Mμ * (T / ↑(n_k + 1))) :=
                        mul_le_mul h_f' h_int_mu (abs_nonneg _) hMf'_nn
                    _ = Mf' * Mμ * (T / ↑(n_k + 1)) := by ring
            _ = ↑(n_k + 1) * (Mf' * Mμ * (T / ↑(n_k + 1))) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            _ = Mf' * Mμ * T := by field_simp
        linarith
      -- E3: QV weighted error |∫½f''σ² - Σ½f''ΔX²| ≤ ½Mf''·Mσ²·T + ½Mf''·Sk
      have hE3_abs : |E3| ≤ 1 / 2 * Mf'' * (Mσ ^ 2 * T + Sk_cap) := by
        -- Integral absolute value bound: |∫½f''σ²| ≤ ½Mf''·Mσ²·T
        have h_int_bnd : |∫ s in Set.Icc 0 u,
            (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
            (X.diffusion s ω) ^ 2 ∂volume| ≤ 1 / 2 * Mf'' * Mσ ^ 2 * T := by
          rw [← Real.norm_eq_abs]
          exact integral_abs_le_of_bdd _ (1 / 2 * Mf'' * Mσ ^ 2) (by positivity)
            (fun s => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have hab1 : |((1 : ℝ) / 2)| = 1 / 2 :=
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
              have hab2 : |(X.diffusion s ω) ^ 2| = (X.diffusion s ω) ^ 2 :=
                abs_of_nonneg (sq_nonneg (X.diffusion s ω))
              rw [hab1, hab2]
              have h1 := hMf'' s (X.process s ω)
              have h3 : (X.diffusion s ω) ^ 2 ≤ Mσ ^ 2 :=
                sq_le_sq' (abs_le.mp (hMσ s ω)).1 (abs_le.mp (hMσ s ω)).2
              nlinarith [abs_nonneg (deriv (deriv (fun x => f s x)) (X.process s ω))])
            u T hu huT
        -- Sum absolute value bound: |Σ½f''ΔX²| ≤ ½Mf''·Sk_cap
        have h_sum_bnd : |∑ i : Fin (n_k + 1),
            (1 : ℝ) / 2 * deriv (deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) x))
              (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) *
            (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω -
             X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) ^ 2| ≤
            1 / 2 * Mf'' * Sk_cap := by
          exact abs_sum_mul_le_of_abs_le_nonneg (s := Finset.univ)
            (c := fun i : Fin (n_k + 1) => (1 : ℝ) / 2 *
              deriv (deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) x))
                (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω))
            (d := fun i : Fin (n_k + 1) =>
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω -
               X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) ^ 2)
            (C := 1 / 2 * Mf'') (by positivity)
            (fun i _ => by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              exact mul_le_mul_of_nonneg_left (hMf'' _ _) (by norm_num))
            (fun i _ => sq_nonneg _)
        -- Triangle: |E3| = |int - sum| ≤ |int| + |sum|
        have h_tri : |E3| ≤ |∫ s in Set.Icc 0 u,
            (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
            (X.diffusion s ω) ^ 2 ∂volume| +
          |∑ i : Fin (n_k + 1),
            (1 : ℝ) / 2 * deriv (deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) x))
              (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) *
            (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω -
             X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) ^ 2| := by
          simp only [E3, itoQVError, cappedPartitionTime, ← Real.norm_eq_abs]
          exact norm_sub_le _ _
        linarith
      -- E4: Taylor remainder |Σ R_i| ≤ 2·Mf''·Sk_cap
      -- Uses c2_taylor_remainder_bound with oscillation bound 2·Mf''
      have hE4_abs : |E4| ≤ 2 * Mf'' * Sk_cap := by
        -- Triangle inequality on sum: |Σ a_i| ≤ Σ |a_i|
        have h_tri : |E4| ≤ ∑ i : Fin (n_k + 1),
            |f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω) -
             f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
              (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) -
             deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) x)
              (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) *
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω -
               X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) -
             (1 : ℝ) / 2 *
              deriv (deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) x))
                (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) *
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω -
               X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) ^ 2| := by
          simp only [E4, itoTaylorError, cappedPartitionTime]
          exact Finset.abs_sum_le_sum_abs _ _
        -- Each |E4_i| ≤ 2·Mf''·ΔX_i² via c2_taylor_remainder_bound
        have h_each : ∀ i : Fin (n_k + 1),
            |f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω) -
             f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u)
              (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) -
             deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) x)
              (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) *
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω -
               X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) -
             (1 : ℝ) / 2 *
              deriv (deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) x))
                (X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) *
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω -
               X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) ^ 2| ≤
            2 * Mf'' *
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω -
               X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) ^ 2 := by
          intro i
          set t_i := min (↑(i : ℕ) * T / ↑(n_k + 1)) u
          set x_i := X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω
          set x_i1 := X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω
          set Δx := x_i1 - x_i with hΔx_def
          -- Oscillation bound: |f''(t_i, y) - f''(t_i, x_i)| ≤ 2·Mf'' for all y
          have h_osc : ∀ y ∈ Set.uIcc x_i (x_i + Δx),
              |deriv (deriv (fun x => f t_i x)) y -
               deriv (deriv (fun x => f t_i x)) x_i| ≤ 2 * Mf'' := by
            intro y _
            calc |deriv (deriv (fun x => f t_i x)) y -
                  deriv (deriv (fun x => f t_i x)) x_i|
                ≤ |deriv (deriv (fun x => f t_i x)) y| +
                  |deriv (deriv (fun x => f t_i x)) x_i| := by
                    simp only [← Real.norm_eq_abs]; exact norm_sub_le _ _
              _ ≤ Mf'' + Mf'' := add_le_add (hMf'' t_i y) (hMf'' t_i x_i)
              _ = 2 * Mf'' := by ring
          -- Apply c2_taylor_remainder_bound
          have h_taylor := c2_taylor_remainder_bound (hf_x t_i) x_i Δx
            (by positivity) h_osc
          -- Rewrite x_i + Δx = x_i1 in the Taylor bound
          have hx_eq : x_i + Δx = x_i1 := by rw [hΔx_def]; ring
          rw [hx_eq] at h_taylor
          exact h_taylor
        -- Sum the bounds: Σ |E4_i| ≤ 2Mf'' · Σ ΔX_i² = 2Mf'' · Sk_cap
        calc |E4| ≤ ∑ i : Fin (n_k + 1), _ := h_tri
          _ ≤ ∑ i : Fin (n_k + 1), (2 * Mf'' *
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n_k + 1)) u) ω -
               X.process (min (↑(i : ℕ) * T / ↑(n_k + 1)) u) ω) ^ 2) :=
            Finset.sum_le_sum fun i _ => h_each i
          _ = 2 * Mf'' * Sk_cap := by rw [← Finset.mul_sum]
      -- Combine: sq ≤ sq of bound, then arithmetic
      have hE1_sq : E1 ^ 2 ≤ (2 * Mft * T) ^ 2 :=
        sq_le_sq' (abs_le.mp hE1_abs).1 (abs_le.mp hE1_abs).2
      have hE2_sq : E2 ^ 2 ≤ (2 * Mf' * Mμ * T) ^ 2 :=
        sq_le_sq' (abs_le.mp hE2_abs).1 (abs_le.mp hE2_abs).2
      have hE3_sq : E3 ^ 2 ≤ (1 / 2 * Mf'' * (Mσ ^ 2 * T + Sk_cap)) ^ 2 :=
        sq_le_sq' (abs_le.mp hE3_abs).1 (abs_le.mp hE3_abs).2
      have hE4_sq : E4 ^ 2 ≤ (2 * Mf'' * Sk_cap) ^ 2 :=
        sq_le_sq' (abs_le.mp hE4_abs).1 (abs_le.mp hE4_abs).2
      -- (a+b)² ≤ 2a²+2b² for E3
      have hE3_expand : (1 / 2 * Mf'' * (Mσ ^ 2 * T + Sk_cap)) ^ 2 ≤
          1 / 2 * Mf'' ^ 2 * (Mσ ^ 2 * T) ^ 2 + 1 / 2 * Mf'' ^ 2 * Sk_cap ^ 2 := by
        nlinarith [sq_nonneg (Mσ ^ 2 * T - Sk_cap)]
      -- Non-negativity for Sk_cap
      have hSk_nn : 0 ≤ Sk_cap := Finset.sum_nonneg fun i _ => sq_nonneg _
      -- Final arithmetic
      nlinarith [sq_nonneg Mf'', sq_nonneg Sk_cap, sq_nonneg (Mft * T),
                  sq_nonneg (Mf' * Mμ * T), sq_nonneg (Mσ ^ 2 * T)]
    have hSk_eq : Sk_cap = Sk_unc := by
      simp only [Sk_cap, Sk_unc, u]
      norm_num only [Nat.cast_add, Nat.cast_one]
      apply Finset.sum_congr rfl
      intro i _
      rw [min_eq_left (partitionPoint_le_terminal T hT.le n_k i),
        min_eq_left (partitionPoint_left_le_terminal T hT.le n_k i)]
    have hSk_sq : Sk_cap ^ 2 ≤
        2 * (Sk_unc - QV) ^ 2 + 2 * QV ^ 2 := by
      rw [hSk_eq]
      nlinarith [sq_nonneg (Sk_unc - 2 * QV)]
    have hC_rand : C_rand = 18 * Mf'' ^ 2 := by
      simp only [C_rand]
      ring
    have hD : C_det + 18 * Mf'' ^ 2 * Sk_cap ^ 2 ≤
        C_det + 2 * C_rand * (Sk_unc - QV) ^ 2 +
          2 * C_rand * QV ^ 2 := by
      rw [hC_rand]
      nlinarith [hSk_sq, sq_nonneg Mf'', sq_nonneg (Sk_unc - QV),
        sq_nonneg QV]
    linarith [hω, hA, hD]
  -- (4) f_k → 0 a.e.: error² → 0 along the sub-subsequence
  · -- Step 1: Get error decomposition for ALL k simultaneously
    have h_decomp_all : ∀ᵐ ω ∂μ, ∀ k,
        (siIncrementApprox X f T (ns (ms k)) u ω - itoRemainderModel X f u ω)^2 ≤
          4 * ((itoTimeError X f T (ns (ms k)) u ω) ^ 2 +
            (itoDriftError X f T (ns (ms k)) u ω) ^ 2 +
            (itoQVError X f T (ns (ms k)) u ω) ^ 2 +
            (itoTaylorError X f T (ns (ms k)) u ω) ^ 2) := by
      rw [ae_all_iff]; intro k
      exact ito_error_decomposition X f hf_x T hT (ns (ms k)) u hu huT herror_int
    -- Step 2: Squeeze: 0 ≤ error² ≤ 4*(E1²+E2²+E3²+E4²) → 0
    filter_upwards [h_decomp_all, h_E3_ae_raw, h_taylor_ae, X.process_continuous]
      with ω hdecomp h_e3 h_e4 hcont
    simp only [itoTimeError, itoDriftError, itoQVError, itoTaylorError,
      cappedPartitionTime] at hdecomp
    apply squeeze_zero (fun k => sq_nonneg _) hdecomp
    -- Goal: Tendsto (fun k => 4*(E1²+E2²+E3²+E4²)) atTop (nhds 0)
    -- Decompose into 4 individual convergences using tendsto_four_sq_sum
    apply tendsto_four_sq_sum
    · -- E1 (time-Riemann error) → 0: ∫∂ₜf ds - Σ[f(τ_{i+1},X_{i+1}) - f(τᵢ,X_{i+1})] → 0
      -- By FTC: f(τᵢ₊₁,x) - f(τᵢ,x) = ∫_{τᵢ}^{τᵢ₊₁} ∂ₜf(s,x) ds
      -- By integral splitting + subtraction: E1 = Σ ∫_{Iᵢ} [∂ₜf(s,X(s)) - ∂ₜf(s,X(τᵢ₊₁))] ds
      -- Per-interval UC bound: |∂ₜf(s,X(s)) - ∂ₜf(s,X(τᵢ₊₁))| < η
      -- Sum bound: Σ η·Δτᵢ = η·u < ε
      rw [Metric.tendsto_atTop]; intro ε hε
      have hXω_uc : UniformContinuousOn (fun s => X.process s ω) (Set.Icc 0 u) :=
        isCompact_Icc.uniformContinuousOn_of_continuous
          (hcont.continuousOn.mono (Set.Icc_subset_Icc_right huT))
      obtain ⟨R, hR_pos, hR⟩ := exists_pos_abs_bound_on_Icc
        (hcont.continuousOn.mono (Set.Icc_subset_Icc_right huT))
      set K_e1 := Set.Icc (0 : ℝ) u ×ˢ Metric.closedBall (0 : ℝ) R
      have hK_cpt : IsCompact K_e1 := isCompact_Icc.prod (isCompact_closedBall 0 R)
      have hft_uc : UniformContinuousOn
          (fun p : ℝ × ℝ => deriv (fun t => f t p.2) p.1) K_e1 :=
        hK_cpt.uniformContinuousOn_of_continuous hf_t_cont.continuousOn
      set η := ε / (u + 1) with hη_def
      have h_denom_pos : 0 < u + 1 := by linarith
      have hη_pos : 0 < η := div_pos hε h_denom_pos
      obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := (Metric.uniformContinuousOn_iff.mp hft_uc) η hη_pos
      obtain ⟨δ_X, hδ_X_pos, hδ_X⟩ :=
        (Metric.uniformContinuousOn_iff.mp hXω_uc) δ_f hδ_f_pos
      obtain ⟨N_m, hN_m⟩ := (Metric.tendsto_atTop.mp h_width) δ_X hδ_X_pos
      refine ⟨N_m, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero]
      set nk := ns (ms k) + 1 with hnk_def
      have hnk_pos : (0 : ℝ) < ↑nk := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hmesh : T / ↑nk < δ_X := by
        have := hN_m k hk
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg hT.le (Nat.cast_nonneg _))] at this
      -- |E1_k| ≤ η·u < ε via FTC + integral splitting + UC + telescoping
      -- Uses ftc_set_integral + integral_eq_sum_capped_intervals +
      -- norm_setIntegral_le_of_norm_le_const + sum_capped_partition_widths.
      -- Per-interval: for s ∈ [τᵢ, τᵢ₊₁], |s - τᵢ₊₁| ≤ T/nk < δ_X,
      -- so |X(s) - X(τᵢ₊₁)| < δ_f by UC of X.
      -- Then dist((s,X(s)), (s,X(τᵢ₊₁))) = |X(s)-X(τᵢ₊₁)| < δ_f,
      -- so |∂ₜf(s,X(s)) - ∂ₜf(s,X(τᵢ₊₁))| < η by UC of ∂ₜf on K.
      calc |∫ s in Set.Icc 0 u,
            deriv (fun t => f t (X.process s ω)) s ∂volume -
          ∑ i : Fin nk,
            (f (min ((↑(i : ℕ) + 1) * T / ↑nk) u)
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω) -
             f (min (↑(i : ℕ) * T / ↑nk) u)
              (X.process (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω))|
          ≤ η * u := by
            -- Integrability of s ↦ ∂ₜf(s, X(s,ω)) on [0,u]
            have hg_int : IntegrableOn
                (fun s => deriv (fun t => f t (X.process s ω)) s)
                (Set.Icc 0 u) volume :=
              (hf_t_cont.comp (continuous_id.prodMk hcont)).continuousOn.integrableOn_compact
                isCompact_Icc
            -- Apply partition error bound with C = η, n = ns (ms k)
            apply partition_error_bound hg_int hη_pos.le hT hu huT
            -- Per-interval bound: |∫_{Iᵢ} ∂ₜf(s,X(s)) - c(i)| ≤ η·Δτ
            intro i
            -- Interval monotonicity
            obtain ⟨hτ_le, hτ_lo_nn, hτ_hi_le_u, hwidth, hτ_sub⟩ :=
              capped_partition_cell_geometry hT hu (Nat.cast_pos.mp hnk_pos) i
            -- FTC: f(τ_{i+1}, x) - f(τ_i, x) = ∫ ∂ₜf(s, x) ds
            have hftc :
                f (min ((↑(i : ℕ) + 1) * T / ↑nk) u)
                  (X.process (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω) -
                f (min (↑(i : ℕ) * T / ↑nk) u)
                  (X.process (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω) =
                ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                    (min ((↑(i : ℕ) + 1) * T / ↑nk) u),
                  deriv (fun t => f t
                    (X.process (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω)) s
                  ∂volume :=
              ftc_set_integral
                (hf_t (X.process (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω))
                (hf_t_cont.comp (continuous_id.prodMk continuous_const))
                hτ_le
            rw [hftc]
            -- ∫g - ∫h = ∫(g-h)
            have hg_sub : IntegrableOn
                (fun s => deriv (fun t => f t (X.process s ω)) s)
                (Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                  (min ((↑(i : ℕ) + 1) * T / ↑nk) u)) volume :=
              hg_int.mono_set hτ_sub
            have hh_sub : IntegrableOn
                (fun s => deriv (fun t => f t
                  (X.process (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω)) s)
                (Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                  (min ((↑(i : ℕ) + 1) * T / ↑nk) u)) volume :=
              (hf_t_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
                isCompact_Icc
            rw [(MeasureTheory.integral_sub hg_sub hh_sub).symm]
            -- Pointwise bound: |∂ₜf(s,X(s)) - ∂ₜf(s,X(τ_hi))| ≤ η
            have hpw : ∀ s ∈ Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                (min ((↑(i : ℕ) + 1) * T / ↑nk) u),
                ‖deriv (fun t => f t (X.process s ω)) s -
                 deriv (fun t => f t
                  (X.process (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω)) s‖
                ≤ η := by
              intro s hs
              rw [Real.norm_eq_abs]
              have hs_mem : s ∈ Set.Icc 0 u := hτ_sub hs
              have hτ_mem : min ((↑(i : ℕ) + 1) * T / ↑nk) u ∈
                  Set.Icc (0 : ℝ) u :=
                ⟨hτ_lo_nn.trans hτ_le, hτ_hi_le_u⟩
              -- |s - τ_hi| < δ_X via mesh bound
              have hdist_s : dist s
                  (min ((↑(i : ℕ) + 1) * T / ↑nk) u) < δ_X := by
                rw [Real.dist_eq, abs_sub_comm,
                    abs_of_nonneg (by linarith [hs.2])]
                linarith [hs.1, hwidth, hmesh]
              -- UC of X gives |X(s) - X(τ_hi)| < δ_f
              have hdist_X : dist (X.process s ω)
                  (X.process (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω) <
                  δ_f :=
                hδ_X s hs_mem _ hτ_mem hdist_s
              -- K membership
              have h1 : (s, X.process s ω) ∈ K_e1 :=
                ⟨hs_mem, Metric.mem_closedBall.mpr (by
                  rw [dist_zero_right, Real.norm_eq_abs]
                  exact hR s hs_mem)⟩
              have h2 : (s, X.process
                  (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω) ∈ K_e1 :=
                ⟨hs_mem, Metric.mem_closedBall.mpr (by
                  rw [dist_zero_right, Real.norm_eq_abs]
                  exact hR _ hτ_mem)⟩
              -- Product distance = X distance (same first component)
              have hdist_prod : dist (s, X.process s ω)
                  (s, X.process
                    (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω) < δ_f := by
                rw [dist_prod_same_left]; exact hdist_X
              -- UC of ∂ₜf gives the bound
              have huc := hδ_f _ h1 _ h2 hdist_prod
              rw [Real.dist_eq] at huc; exact le_of_lt huc
            -- |∫(g-h)| ≤ η · Δτ
            calc |∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                    (min ((↑(i : ℕ) + 1) * T / ↑nk) u),
                  (deriv (fun t => f t (X.process s ω)) s -
                   deriv (fun t => f t
                    (X.process (min ((↑(i : ℕ) + 1) * T / ↑nk) u) ω)) s)
                  ∂volume|
                ≤ η * volume.real (Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                    (min ((↑(i : ℕ) + 1) * T / ↑nk) u)) := by
                  rw [← Real.norm_eq_abs]
                  exact norm_setIntegral_le_of_norm_le_const
                    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hpw
              _ = η * (min ((↑(i : ℕ) + 1) * T / ↑nk) u -
                  min (↑(i : ℕ) * T / ↑nk) u) := by
                  rw [Measure.real, Real.volume_Icc,
                      ENNReal.toReal_ofReal (sub_nonneg.mpr hτ_le)]
        _ < ε := by
            rw [hη_def]
            calc ε / (u + 1) * u = ε * (u / (u + 1)) := by ring
              _ < ε * 1 := by
                  apply mul_lt_mul_of_pos_left _ hε
                  rw [div_lt_one h_denom_pos]; linarith
              _ = ε := mul_one ε
    · -- E2 (drift-Riemann error) → 0: ∫f'μ ds - Σ f'ᵢ·∫μ dsᵢ → 0
      -- By integral splitting: ∫₀ᵘ f'·μ = Σ ∫_{Iᵢ} f'·μ
      -- E2 = Σ [∫_{Iᵢ} f'·μ - f'ᵢ·∫_{Iᵢ} μ] = Σ ∫_{Iᵢ} (f'-f'ᵢ)·μ
      -- Per-interval: |f'(s,X(s)) - f'(τᵢ,X(τᵢ))| < η (UC of f', UC of X)
      -- Sum bound: Σ η·Mμ·Δτᵢ = η·Mμ·u < ε
      rw [Metric.tendsto_atTop]; intro ε hε
      have hXω_uc : UniformContinuousOn (fun s => X.process s ω) (Set.Icc 0 u) :=
        isCompact_Icc.uniformContinuousOn_of_continuous
          (hcont.continuousOn.mono (Set.Icc_subset_Icc_right huT))
      obtain ⟨R, hR_pos, hR⟩ := exists_pos_abs_bound_on_Icc
        (hcont.continuousOn.mono (Set.Icc_subset_Icc_right huT))
      set K_e2 := Set.Icc (0 : ℝ) u ×ˢ Metric.closedBall (0 : ℝ) R
      have hK_cpt : IsCompact K_e2 := isCompact_Icc.prod (isCompact_closedBall 0 R)
      have hf'_uc_K : UniformContinuousOn
          (fun p : ℝ × ℝ => deriv (fun x => f p.1 x) p.2) K_e2 :=
        hK_cpt.uniformContinuousOn_of_continuous hf'_cont.continuousOn
      set η := ε / (Mμ * u + 1) with hη_def
      have h_denom_pos : 0 < Mμ * u + 1 := by linarith [mul_nonneg hMμ_nn hu]
      have hη_pos : 0 < η := div_pos hε h_denom_pos
      obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := (Metric.uniformContinuousOn_iff.mp hf'_uc_K) η hη_pos
      obtain ⟨δ_X, hδ_X_pos, hδ_X⟩ :=
        (Metric.uniformContinuousOn_iff.mp hXω_uc) (δ_f / 2) (by linarith)
      obtain ⟨N_m, hN_m⟩ := (Metric.tendsto_atTop.mp h_width)
        (min (δ_f / 2) δ_X) (by positivity)
      refine ⟨N_m, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero]
      set nk := ns (ms k) + 1 with hnk_def
      have hnk_pos : (0 : ℝ) < ↑nk := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hmesh : T / ↑nk < min (δ_f / 2) δ_X := by
        have := hN_m k hk
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg hT.le (Nat.cast_nonneg _))] at this
      -- |E2_k| ≤ η·Mμ·u < ε via integral splitting + UC + bounded drift + telescoping
      -- Uses integral_eq_sum_capped_intervals + integral linearity +
      -- norm_setIntegral_le_of_norm_le_const + sum_capped_partition_widths.
      -- Per-interval: for s ∈ [τᵢ, τᵢ₊₁]:
      --   |s - τᵢ| ≤ T/nk < δ_f/2, |X(s) - X(τᵢ)| < δ_f/2 (UC of X)
      --   dist((s,X(s)), (τᵢ,X(τᵢ))) = max(|s-τᵢ|, |X(s)-X(τᵢ)|) < δ_f
      --   |f'(s,X(s)) - f'(τᵢ,X(τᵢ))| < η by UC of f' on K
      --   |∫_{Iᵢ} (f'-f'ᵢ)·μ| ≤ η·Mμ·Δτᵢ
      calc |∫ s in Set.Icc 0 u,
            deriv (fun x => f s x) (X.process s ω) * X.drift s ω ∂volume -
          ∑ i : Fin nk,
            deriv (fun x => f (min (↑(i : ℕ) * T / ↑nk) u) x)
              (X.process (min (↑(i : ℕ) * T / ↑nk) u) ω) *
            (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                (min ((↑(i : ℕ) + 1) * T / ↑nk) u),
              X.drift s ω ∂volume)|
          ≤ η * Mμ * u := by
            -- Integrability of s ↦ f'(s,X(s))·μ(s) on [0,u]
            have hIcc_fin : volume (Set.Icc (0 : ℝ) u) ≠ ⊤ := by
              rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
            have hg_int : IntegrableOn
                (fun s => deriv (fun x => f s x) (X.process s ω) * X.drift s ω)
                (Set.Icc 0 u) volume :=
              Integrable.mono'
                (show IntegrableOn (fun _ => Mf' * Mμ) _ _ from
                  integrableOn_const hIcc_fin)
                ((hf'_cont.comp (continuous_id.prodMk hcont)).aestronglyMeasurable.restrict.mul
                  (X.drift_time_integrable ω u hu).aestronglyMeasurable)
                (ae_of_all _ fun s => le_trans (norm_mul_le _ _) (by
                  simp only [Real.norm_eq_abs]
                  exact mul_le_mul (hMf' s _) (hMμ s ω) (abs_nonneg _) hMf'_nn))
            -- Apply partition error bound with C = η * Mμ
            apply partition_error_bound hg_int (mul_nonneg hη_pos.le hMμ_nn) hT hu huT
            -- Per-interval bound
            intro i
            -- Interval setup (same as E1)
            obtain ⟨hτ_le, hτ_lo_nn, hτ_hi_le_u, hwidth, hτ_sub⟩ :=
              capped_partition_cell_geometry hT hu (Nat.cast_pos.mp hnk_pos) i
            -- Abbreviate τ_lo = min(i*T/nk, u) for the evaluation point
            -- Note: E2 evaluates f' at τ_lo (not τ_hi as in E1)
            set f'_val := deriv (fun x => f (min (↑(i : ℕ) * T / ↑nk) u) x)
              (X.process (min (↑(i : ℕ) * T / ↑nk) u) ω)
            -- Factor constant: f'ᵢ * ∫μ = ∫ f'ᵢ·μ
            rw [show f'_val * (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                (min ((↑(i : ℕ) + 1) * T / ↑nk) u), X.drift s ω ∂volume) =
                ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                  (min ((↑(i : ℕ) + 1) * T / ↑nk) u),
                f'_val * X.drift s ω ∂volume from
              (integral_const_mul f'_val _).symm]
            -- Integrability on sub-interval
            have hg_sub : IntegrableOn
                (fun s => deriv (fun x => f s x) (X.process s ω) * X.drift s ω)
                (Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                  (min ((↑(i : ℕ) + 1) * T / ↑nk) u)) volume :=
              hg_int.mono_set hτ_sub
            have hh_sub : IntegrableOn
                (fun s => f'_val * X.drift s ω)
                (Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                  (min ((↑(i : ℕ) + 1) * T / ↑nk) u)) volume :=
              (X.drift_time_integrable ω u hu).mono_set hτ_sub |>.const_mul f'_val
            -- ∫g - ∫h = ∫(g-h)
            rw [(MeasureTheory.integral_sub hg_sub hh_sub).symm]
            -- Pointwise bound: ‖g(s) - h(s)‖ ≤ η*Mμ
            have hpw : ∀ s ∈ Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                (min ((↑(i : ℕ) + 1) * T / ↑nk) u),
                ‖deriv (fun x => f s x) (X.process s ω) * X.drift s ω -
                 f'_val * X.drift s ω‖ ≤ η * Mμ := by
              intro s hs
              -- g(s) - h(s) = (f'(s,X(s)) - f'(τ,X(τ))) * μ(s)
              rw [show deriv (fun x => f s x) (X.process s ω) * X.drift s ω -
                  f'_val * X.drift s ω =
                  (deriv (fun x => f s x) (X.process s ω) - f'_val) *
                  X.drift s ω from by ring]
              rw [Real.norm_eq_abs, abs_mul]
              -- |f'(s,X(s)) - f'(τ,X(τ))| < η and |μ(s)| ≤ Mμ
              have hs_mem : s ∈ Set.Icc 0 u := hτ_sub hs
              have hτ_mem : min (↑(i : ℕ) * T / ↑nk) u ∈ Set.Icc (0 : ℝ) u :=
                ⟨hτ_lo_nn, hτ_le.trans hτ_hi_le_u⟩
              -- Time distance: |s - τᵢ| < δ_f/2
              have hdist_time : dist s (min (↑(i : ℕ) * T / ↑nk) u) <
                  δ_f / 2 := by
                rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
                linarith [hs.2, hwidth, lt_min_iff.mp hmesh]
              -- Space distance: |X(s) - X(τᵢ)| < δ_f/2
              have hdist_X : dist (X.process s ω)
                  (X.process (min (↑(i : ℕ) * T / ↑nk) u) ω) < δ_f / 2 := by
                apply hδ_X s hs_mem _ hτ_mem
                rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
                linarith [hs.2, hwidth, (lt_min_iff.mp hmesh).2]
              -- K membership
              have h1 : (s, X.process s ω) ∈ K_e2 :=
                ⟨hs_mem, Metric.mem_closedBall.mpr (by
                  rw [dist_zero_right, Real.norm_eq_abs]; exact hR s hs_mem)⟩
              have h2 : (min (↑(i : ℕ) * T / ↑nk) u,
                  X.process (min (↑(i : ℕ) * T / ↑nk) u) ω) ∈ K_e2 :=
                ⟨hτ_mem, Metric.mem_closedBall.mpr (by
                  rw [dist_zero_right, Real.norm_eq_abs]; exact hR _ hτ_mem)⟩
              -- Product distance < δ_f (both components < δ_f/2)
              have hdist_prod : dist (s, X.process s ω)
                  (min (↑(i : ℕ) * T / ↑nk) u,
                   X.process (min (↑(i : ℕ) * T / ↑nk) u) ω) < δ_f := by
                simp only [Prod.dist_eq]
                exact max_lt (by linarith [hdist_time]) (by linarith [hdist_X])
              -- UC of f' gives |f'(s,X(s)) - f'(τ,X(τ))| < η
              have huc := hδ_f _ h1 _ h2 hdist_prod
              rw [Real.dist_eq] at huc
              -- Final: |f'-f'ᵢ| * |μ| ≤ η * Mμ
              exact mul_le_mul (le_of_lt huc) (hMμ s ω) (abs_nonneg _) hη_pos.le
            -- |∫(g-h)| ≤ (η*Mμ) · Δτ
            calc |∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑nk) u)
                    (min ((↑(i : ℕ) + 1) * T / ↑nk) u),
                  (deriv (fun x => f s x) (X.process s ω) * X.drift s ω -
                   f'_val * X.drift s ω) ∂volume|
                ≤ (η * Mμ) * volume.real (Set.Icc
                    (min (↑(i : ℕ) * T / ↑nk) u)
                    (min ((↑(i : ℕ) + 1) * T / ↑nk) u)) := by
                  rw [← Real.norm_eq_abs]
                  exact norm_setIntegral_le_of_norm_le_const
                    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hpw
              _ = (η * Mμ) * (min ((↑(i : ℕ) + 1) * T / ↑nk) u -
                  min (↑(i : ℕ) * T / ↑nk) u) := by
                  rw [Measure.real, Real.volume_Icc,
                      ENNReal.toReal_ofReal (sub_nonneg.mpr hτ_le)]
        _ < ε := by
            rw [hη_def]
            calc ε / (Mμ * u + 1) * Mμ * u
                = ε * (Mμ * u / (Mμ * u + 1)) := by ring
              _ < ε * 1 := by
                  apply mul_lt_mul_of_pos_left _ hε
                  rw [div_lt_one h_denom_pos]; linarith
              _ = ε := mul_one ε
    · -- E3 (weighted QV error) → 0: ∫½f''σ² ds - Σ ½f''ᵢ·(ΔXᵢ)² → 0
      exact h_e3
    · exact h_e4
  · filter_upwards [h_qv_ae] with ω hω
    have hdiff : Filter.Tendsto (fun k =>
        (∑ i : Fin (ns (ms k) + 1),
          (X.process ((↑(i : ℕ) + 1) * T / ↑(ns (ms k) + 1)) ω -
           X.process (↑(i : ℕ) * T / ↑(ns (ms k) + 1)) ω) ^ 2 -
         X.quadraticVariation T ω) ^ 2) atTop (nhds 0) := by
      simpa [sub_self] using
        (hω.sub (tendsto_const_nhds (x := X.quadraticVariation T ω))).pow 2
    have h1 := hdiff.const_mul (2 * C_rand)
    rw [mul_zero] at h1
    have h2 := h1.const_add C_det
    rw [add_zero] at h2
    exact h2.add tendsto_const_nhds
  · intro k
    exact si_increment_diff_sq_integrable X f hf_x ⟨Mf', hMf'⟩
      T hT.le (ns (ms k)) u hu hrem_int_u hrem_sq_int_u
  · intro k
    exact ((integrable_const C_det).add
      ((qv_diff_sq_integrable X hMμ hMσ T hT (ns (ms k))).const_mul
        (2 * C_rand))).add
      ((qv_sq_integrable X hMσ T hT.le).const_mul (2 * C_rand))
  · exact (integrable_const C_det).add
      ((qv_sq_integrable X hMσ T hT.le).const_mul (2 * C_rand))
  · have hD : ∀ k, Integrable (fun ω => 2 * C_rand *
        (∑ i : Fin (ns (ms k) + 1),
          (X.process ((↑(i : ℕ) + 1) * T / ↑(ns (ms k) + 1)) ω -
           X.process (↑(i : ℕ) * T / ↑(ns (ms k) + 1)) ω) ^ 2 -
         X.quadraticVariation T ω) ^ 2) μ :=
      fun k => (qv_diff_sq_integrable X hMμ hMσ T hT
        (ns (ms k))).const_mul (2 * C_rand)
    have hQ : Integrable (fun ω =>
        2 * C_rand * (X.quadraticVariation T ω) ^ 2) μ :=
      (qv_sq_integrable X hMσ T hT.le).const_mul (2 * C_rand)
    have hsplit : ∀ k, ∫ ω, (C_det + 2 * C_rand *
          (∑ i : Fin (ns (ms k) + 1),
            (X.process ((↑(i : ℕ) + 1) * T / ↑(ns (ms k) + 1)) ω -
             X.process (↑(i : ℕ) * T / ↑(ns (ms k) + 1)) ω) ^ 2 -
           X.quadraticVariation T ω) ^ 2 +
          2 * C_rand * (X.quadraticVariation T ω) ^ 2) ∂μ =
        (∫ ω, (C_det + 2 * C_rand *
          (X.quadraticVariation T ω) ^ 2) ∂μ) +
        ∫ ω, (2 * C_rand *
          (∑ i : Fin (ns (ms k) + 1),
            (X.process ((↑(i : ℕ) + 1) * T / ↑(ns (ms k) + 1)) ω -
             X.process (↑(i : ℕ) * T / ↑(ns (ms k) + 1)) ω) ^ 2 -
           X.quadraticVariation T ω) ^ 2) ∂μ := by
      intro k
      let D : Ω → ℝ := fun ω => 2 * C_rand *
          (∑ i : Fin (ns (ms k) + 1),
            (X.process ((↑(i : ℕ) + 1) * T / ↑(ns (ms k) + 1)) ω -
             X.process (↑(i : ℕ) * T / ↑(ns (ms k) + 1)) ω) ^ 2 -
           X.quadraticVariation T ω) ^ 2
      let Q : Ω → ℝ := fun ω =>
        2 * C_rand * (X.quadraticVariation T ω) ^ 2
      have hD' : Integrable D μ := hD k
      have hQ' : Integrable Q μ := hQ
      change (∫ ω, (C_det + D ω) + Q ω ∂μ) =
        (∫ ω, C_det + Q ω ∂μ) + ∫ ω, D ω ∂μ
      calc
        _ = (∫ ω, C_det + D ω ∂μ) + ∫ ω, Q ω ∂μ := by
          simpa only [Pi.add_apply] using
            integral_add ((integrable_const C_det).add hD') hQ'
        _ = ((∫ ω, C_det ∂μ) + ∫ ω, D ω ∂μ) + ∫ ω, Q ω ∂μ := by
          rw [integral_add (integrable_const C_det) hD']
        _ = (∫ ω, C_det + Q ω ∂μ) + ∫ ω, D ω ∂μ := by
          rw [integral_add (integrable_const C_det) hQ']
          ring
    simp_rw [hsplit]
    have hD_zero : Filter.Tendsto (fun k => ∫ ω, 2 * C_rand *
        (∑ i : Fin (ns (ms k) + 1),
          (X.process ((↑(i : ℕ) + 1) * T / ↑(ns (ms k) + 1)) ω -
           X.process (↑(i : ℕ) * T / ↑(ns (ms k) + 1)) ω) ^ 2 -
         X.quadraticVariation T ω) ^ 2 ∂μ) atTop (nhds 0) := by
      have h := h_qv_L2_nsms.const_mul (2 * C_rand)
      rw [mul_zero] at h
      exact h.congr fun k => (integral_const_mul _ _).symm
    simpa using (tendsto_const_nhds.add hD_zero)

/-- The Itô remainder is adapted on nonnegative times.

It is the `L²` limit of the adapted SI-increment approximations. An
almost-everywhere convergent subsequence and completeness of the filtration
then identify the remainder as an `F_t`-measurable random variable. -/
theorem itoRemainder_adapted {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ)
    (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaRegularity X f)
    (hrem_int : ∀ t, 0 ≤ t → Integrable (itoRemainderModel X f t) μ)
    (hrem_sq_int : ∀ t, 0 ≤ t →
      Integrable (fun ω => (itoRemainderModel X f t ω)^2) μ)
    (u : ℝ) (hu : 0 ≤ u) :
    @Measurable Ω ℝ (F.σ_algebra u) _ (itoRemainderModel X f u) := by
  let hf_x := H.space_contDiff
  let hf_x_bdd := H.space_deriv_bounded
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hzero : itoRemainderModel X f 0 = fun _ => 0 := by
      funext ω
      unfold itoRemainderModel
      have hmeas_zero : volume.restrict (Set.Icc (0 : ℝ) 0) = 0 := by
        rw [Measure.restrict_eq_zero, Set.Icc_self]
        simp
      rw [hmeas_zero, integral_zero_measure]
      ring
    rw [hzero]
    exact measurable_const
  · have hL2 := si_increment_L2_convergence X f H u hu_pos
      (hrem_int u hu) (hrem_sq_int u hu)
    have hint : ∀ n, Integrable
        (fun ω => (siIncrementApprox X f u n u ω - itoRemainderModel X f u ω)^2) μ :=
      fun n => si_increment_diff_sq_integrable X f hf_x hf_x_bdd
        u hu n u hu (hrem_int u hu) (hrem_sq_int u hu)
    have happ_asm : ∀ n, AEStronglyMeasurable (siIncrementApprox X f u n u) μ :=
      fun n => ((si_increment_adapted X f hf_x u hu n u hu).mono
        (F.le_ambient u) le_rfl).aestronglyMeasurable
    obtain ⟨ms, _, hlim⟩ := L2_to_ae_subseq hL2 hint happ_asm
      (hrem_int u hu).aestronglyMeasurable
    exact Filtration.measurable_of_tendsto_ae X.usual_conditions
      (fun n => si_increment_adapted X f hf_x u hu (ms n) u hu) hlim

end SPDE
