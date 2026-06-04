# stochasticpde-itocalculus

A complete, sorry-free formalization of the **Itô formula** in Lean 4 with Mathlib.
Extracted and streamlined from the `StochasticPDE/ItoCalculus/` monorepo
(33 files, ~24k lines).

## Main Theorem

**`ito_formula_textbook`** ([ItoFormulaCoreBridge.lean](StochasticPDE/ItoCalculus/ItoFormulaCoreBridge.lean))
is the primary public statement. For a function `f : ℝ → ℝ → ℝ` that is
`C²` in space and differentiable in time, applied to an Itô process

```text
X_t = X_0 + ∫₀ᵗ μ_s ds + ∫₀ᵗ σ_s dW_s,
```

it returns a bundled `NonnegativeMartingale F μ ℝ` whose process is

```
M_t = f(t, X_t) - f(0, X_0) - ∫₀ᵗ [∂_t f + ∂_x f · μ + ½ ∂²_x f · σ²] ds
```

and proves the Itô decomposition. Adaptedness and integrability are fields of
the returned martingale, alongside the set-integral martingale identity.

The analytic assumptions are collected in `ItoFormulaHypotheses`. The older
`ito_formula_core` theorem remains as an unbundled compatibility interface.

## File Structure

### Foundations
| File | Lines | Description |
|------|-------|-------------|
| [Basic.lean](StochasticPDE/ItoCalculus/Basic.lean) | ~300 | Filtrations, adapted processes, usual conditions, stopping times |
| [Probability.lean](StochasticPDE/ItoCalculus/Probability.lean) | ~700 | IsGaussian, Gaussian moments (3rd=0, 4th=3σ⁴), independence helpers |
| [BrownianMotion.lean](StochasticPDE/ItoCalculus/BrownianMotion.lean) | ~350 | BM relative to a filtration, natural-filtration refinement, bracket certificate |

### Simple Stochastic Integrals
| File | Lines | Description |
|------|-------|-------------|
| [ElementaryProcess.lean](StochasticPDE/ItoCalculus/ElementaryProcess.lean) | ~130 | Textbook bounded elementary predictable processes |
| [SimpleProcess.lean](StochasticPDE/ItoCalculus/SimpleProcess.lean) | ~350 | Legacy finite-step implementation representation |
| [CommonRefinement.lean](StochasticPDE/ItoCalculus/CommonRefinement.lean) | ~1400 | Partition merging, refinement preserves integral, linearity |
| [L2LimitInfrastructure.lean](StochasticPDE/ItoCalculus/L2LimitInfrastructure.lean) | ~300 | L² limit preserves martingale set-integral property |
| [ItoIntegralProperties.lean](StochasticPDE/ItoCalculus/ItoIntegralProperties.lean) | ~250 | SI integrability, sub-square integrability, martingale property bridge |

### Itô Isometry
| File | Lines | Description |
|------|-------|-------------|
| [ProductL2Convergence.lean](StochasticPDE/ItoCalculus/ProductL2Convergence.lean) | ~250 | Cauchy-Schwarz for integrals, product L² convergence |
| [IteratedProductConvergence.lean](StochasticPDE/ItoCalculus/IteratedProductConvergence.lean) | ~210 | Fubini-based iterated integral convergence |
| [IsometryAt.lean](StochasticPDE/ItoCalculus/IsometryAt.lean) | ~580 | E[(∫₀ᵗ H dW)²] = E[∫₀ᵗ H² ds], bilinear isometry |

### L² Stochastic Integration
| File | Lines | Description |
|------|-------|-------------|
| [StochasticIntegration.lean](StochasticPDE/ItoCalculus/StochasticIntegration.lean) | ~1720 | ItoIntegral (L² limit), Itô isometry, ItoProcess structure, martingale property |
| [ItoProcessCore.lean](StochasticPDE/ItoCalculus/ItoProcessCore.lean) | ~260 | Core/Regularity split for ItoProcess, adapter layer |
| [ItoRemainderDef.lean](StochasticPDE/ItoCalculus/ItoRemainderDef.lean) | ~55 | Definition of the Itô formula remainder M_t |
| [AdaptedLimit.lean](StochasticPDE/ItoCalculus/AdaptedLimit.lean) | ~80 | a.e. modification preserves measurability under usual conditions |

### Moment Bounds & Continuity
| File | Lines | Description |
|------|-------|-------------|
| [ItoFormulaInfrastructure.lean](StochasticPDE/ItoCalculus/ItoFormulaInfrastructure.lean) | ~600 | Gaussian 4th moment, BM quartic bound, partition infrastructure |
| [QuarticBound.lean](StochasticPDE/ItoCalculus/QuarticBound.lean) | ~1820 | E[(∫σ dW)⁴] ≤ 3Mσ⁴(t−s)² via induction + Fatou |
| [TaylorRemainder.lean](StochasticPDE/ItoCalculus/TaylorRemainder.lean) | ~150 | C² Taylor remainder bound \|R₂\| ≤ C·h² |
| [KolmogorovChentsov/](StochasticPDE/ItoCalculus/KolmogorovChentsov/) | ~1020 | Continuous modification theorem (4 files) |
| [SIContinuity.lean](StochasticPDE/ItoCalculus/SIContinuity.lean) | ~190 | SI has continuous modification via KC with p=4, q=2 |
| [ProcessContinuity.lean](StochasticPDE/ItoCalculus/ProcessContinuity.lean) | ~80 | Itô process has continuous modification |
| [RemainderIntegrability.lean](StochasticPDE/ItoCalculus/RemainderIntegrability.lean) | ~1090 | Itô remainder is L¹ and L² integrable |

### Quadratic Variation
| File | Lines | Description |
|------|-------|-------------|
| [IsometryTheorems.lean](StochasticPDE/ItoCalculus/IsometryTheorems.lean) | ~790 | Itô isometry for ItoProcess, compensated increment orthogonality |
| [ConditionalIsometry.lean](StochasticPDE/ItoCalculus/ConditionalIsometry.lean) | ~2450 | Conditional Itô isometry: ∫_A [(SI(t₂)−SI(s₂))² − ∫σ²] = 0 |
| [QuadraticVariation.lean](StochasticPDE/ItoCalculus/QuadraticVariation.lean) | ~790 | QV convergence Σ(ΔXᵢ)² → ∫σ² ds in L¹ |
| [QVConvergence.lean](StochasticPDE/ItoCalculus/QVConvergence.lean) | ~2590 | QV discrepancy L² bounds and convergence helpers |
| [WeightedQVBound.lean](StochasticPDE/ItoCalculus/WeightedQVBound.lean) | ~710 | Weighted QV discrepancy for adapted bounded weights |

### Itô Formula Proof
| File | Lines | Description |
|------|-------|-------------|
| [ItoFormulaDecomposition.lean](StochasticPDE/ItoCalculus/ItoFormulaDecomposition.lean) | ~1540 | Telescoping decomposition with 5 error terms |
| [ItoFormulaProof.lean](StochasticPDE/ItoCalculus/ItoFormulaProof.lean) | ~4160 | Main proof: all error terms → 0 in L², remainder is martingale |
| [ItoFormulaCoreBridge.lean](StochasticPDE/ItoCalculus/ItoFormulaCoreBridge.lean) | ~350 | Bundled theorem `ito_formula_textbook` and compatibility adapters |

## Key Definitions

The formalization builds on the following core definitions, all faithfully
modeled in Lean 4 with explicit hypotheses (no axioms or sorry):

### Probability & Filtrations

- **`Filtration Ω ℝ`** — A family of sub-σ-algebras `F_t ⊆ F` indexed by `ℝ`,
  monotone in `t`. Represents the information available at each time.

- **`usualConditions F μ`** — The filtration is right-continuous and complete
  (every μ-null set is F_t-measurable for all t). Required for measurability
  of a.e. modifications.

- **`Filtration.IsNaturalFor F X`** — `F_t` is exactly the σ-algebra generated
  by observations `X_s` for `s ≤ t`.

- **`MartingaleOn F μ E S`** — A martingale on a specified time set `S`.
  `NonnegativeMartingale` specializes this to `[0,∞)`.

- **`IsGaussian X μ m v`** — A random variable `X : Ω → ℝ` is Gaussian with
  mean `m` and variance `v`, characterized via the characteristic function:
  `E[e^{itX}] = e^{imt - vt²/2}`. This definition enables deriving all
  moment identities (E[X³]=0, E[X⁴]=3v²) from the MGF.

- **`IndepRV X Y μ`** — Two random variables are independent (joint measure
  is the product of marginals). Bridges σ-algebra independence to function
  independence.

### Brownian Motion

- **`BrownianMotion Ω μ`** — A Brownian motion relative to its carried
  filtration, with:
  - Independent increments: `W_t - W_s ⊥ W_u - W_v` for disjoint intervals
  - Gaussian increments: `W_t - W_s ~ N(0, t-s)` for `s ≤ t`
  - Initial value: `W_0 = 0` a.s.

- **`NaturalBrownianMotion Ω μ`** — A Brownian motion whose carried filtration
  is proved to be its natural filtration.

- **`QuadraticVariation F μ X`** — A continuous increasing adapted bracket
  certificate starting at zero, with `X² - [X]` a martingale.

### Stochastic Integration

- **`ElementaryPredictableProcess F`** — A bounded step process on a finite
  partition
  `0 = t₀ < t₁ < ⋯ < tₙ` with adapted, bounded values `Hᵢ : Ω → ℝ`
  constant on each interval `[tᵢ, tᵢ₊₁)`.

- **`SimpleProcess F`** — The older implementation format used internally by
  the existing proof chain. `ElementaryPredictableProcess.toSimpleProcess`
  provides the compatibility bridge.

- **`stochasticIntegral_at H W t`** — The simple stochastic integral
  `∑ᵢ Hᵢ(ω) · (W(min(tᵢ₊₁,t)) - W(min(tᵢ,t)))`. Proved to be a
  martingale with the Itô isometry `E[(∫H dW)²] = E[∫H² ds]`.

- **`ItoIntegral F μ T`** — The L² stochastic integral on `[0,T]`, defined
  as the L² limit of simple process integrals. Carries the Itô isometry,
  bilinear isometry, linearity, and martingale property.

### Itô Process

- **`ItoProcess F μ`** — A continuous adapted process with the decomposition
  `X_t = X_0 + ∫₀ᵗ μ(s,ω) ds + SI_t` where `SI_t` is the L² limit of
  simple stochastic integrals against a Brownian motion. Bundled with:
  - `drift`, `diffusion` coefficient functions (jointly measurable, adapted)
  - `BM` the driving Brownian motion
  - `stoch_integral` the stochastic integral process
  - `integral_form` the a.e. decomposition identity
  - `stoch_integral_is_L2_limit` the approximation by simple processes
  - `process_continuous` a.s. path continuity

- **`ItoProcessCore F μ`** — Lightweight core: just dynamics + decomposition.
  **`ItoProcessRegularity`** — The heavy analytic hypotheses (measurability,
  integrability, adaptedness, usual conditions). Split via adapter pattern
  so downstream proofs can depend on minimal assumptions.

### Itô Formula

- **`itoRemainder X f t ω`** — The Itô formula remainder:
  ```
  M_t = f(t, X_t) - f(0, X_0) - ∫₀ᵗ [∂_t f + ∂_x f · μ + ½ ∂²_x f · σ²] ds
  ```
  The main theorem proves this is a martingale.

- **`ItoFormulaHypotheses X f`** — The differentiability, continuity,
  boundedness, and initial square-integrability assumptions for the current
  bounded-coefficient theorem.

- **`itoFormulaMartingaleCore`** — The Itô remainder packaged as a
  `NonnegativeMartingale`.

- **`ito_formula_textbook`** — Returns that martingale and the decomposition
  `f(t, X_t) = f(0, X_0) + drift_integral + M_t`.

- **`ito_formula_core`** — Legacy unbundled theorem retained for compatibility.

## Proof Architecture

The proof constructs stochastic integrals as L² limits of simple (step-process)
integrals and establishes the martingale property of the Itô remainder via:

1. **Foundations** — Filtrations, adapted processes, Brownian motion with
   independent Gaussian increments.
2. **Simple stochastic integrals** — Step-process integrals Σ Hᵢ ΔWᵢ with
   martingale property and Itô isometry E[(∫H dW)²] = E[∫H² ds].
3. **L² limit construction** — Stochastic integral as L² limit of simple
   integrals; martingale property preserved under L² limits.
4. **Gaussian moments & quartic bounds** — E[(ΔW)⁴] = 3(Δt)²;
   E[(∫σ dW)⁴] ≤ 3Mσ⁴(t−s)² by induction on finite sums + Fatou's lemma.
5. **Kolmogorov-Chentsov** — Continuous modification of stochastic integrals
   and Itô processes via dyadic Borel-Cantelli argument (p=4, q=2).
6. **Quadratic variation** — Σ(ΔXᵢ)² → ∫σ² ds in L²; conditional isometry
   ∫_A [(ΔSI)² − ∫σ²] = 0; weighted QV discrepancy bounds.
7. **Error decomposition** — Partition-based telescoping identity with five
   per-step terms (time change, drift, QV, Taylor remainder, SI increment);
   L² convergence of all error terms to zero as mesh → 0.
8. **Itô formula** — The remainder M_t is a martingale; the decomposition
   identity holds a.e.

## Key Properties

- **Zero sorrys** — Every theorem is fully proved
- **No custom axioms** — All mathematical assumptions are explicit hypotheses
- **Sound definitions** — All structures faithfully extracted from the monorepo
- **Self-contained** — Only depends on Mathlib (no other external Lean libraries)

## Build

```bash
lake build StochasticPDE
```

Requires Lean 4.27.0-rc1 and Mathlib (pinned in `lean-toolchain` and `lakefile.toml`).
