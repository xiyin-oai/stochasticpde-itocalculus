# Ito Formula — Proof Architecture

This document describes the proof architecture of the Itô formula as implemented
in the monorepo's `StochasticPDE/ItoCalculus/` folder (39 files, ~26k lines, 0
sorrys in the core proof chain). The split repo aims to reproduce this proof in
streamlined form.

## Main Theorem

`ito_formula_core` (in `ItoFormulaCoreBridge.lean`): For `f : ℝ → ℝ → ℝ`
(time × space) with `C²` spatial regularity and differentiable time dependence,
and an Itô process `X_t = X_0 + ∫₀ᵗ μ ds + SI_t` with bounded drift and
diffusion, there exists a martingale `M_t` (zero at t=0) such that a.e.:

```
f(t, X_t) = f(0, X_0)
  + ∫₀ᵗ [∂_t f(s, X_s) + ∂_x f(s, X_s)·μ(s) + ½ ∂²_x f(s, X_s)·σ(s)²] ds
  + M_t
```

The martingale `M_t` is the Itô remainder `itoRemainderCore`, and its martingale
property is proved via L² approximation by simple stochastic integrals.

## Proof Layers

### Layer 0: Foundations
- **Basic.lean** — Filtration, AdaptedProcess, Martingale, StoppingTime
- **Probability/Basic.lean** — Sub-σ-algebras, IsGaussian, independence
- **Probability/Pythagoras.lean** — L² Pythagoras: E[(Σaᵢ)²] = ΣE[aᵢ²] for orthogonal aᵢ
- **Probability/IndependenceHelpers.lean** — σ-algebra independence → random variable independence
- **SetIntegralHelpers.lean** — ∫_A g·h = 0 for adapted g, independent zero-mean h

### Layer 1: Brownian Motion
- **BrownianMotion.lean** — BM definition (W₀=0, continuous, independent Gaussian increments),
  increment variance E[(W_t−W_s)²] = t−s, Gaussian distribution of increments

### Layer 2: Simple Stochastic Integrals
- **SimpleProcessDef.lean** — `SimpleProcess`: step processes on finite partitions;
  `stochasticIntegral_at`: Σ Hᵢ·(W_{tᵢ₊₁∧u} − W_{tᵢ∧u})
- **CommonRefinement.lean** — Partition refinement preserves integral value;
  `valueAtTime` step function; min-capped reformulation
- **SimpleProcessLinear.lean** — Scaling, linear combinations of simple integrals
- **SimpleIntegralMartingale.lean** — Simple stochastic integrals are martingales:
  ∫_A SI(t) dμ = ∫_A SI(s) dμ for A ∈ F_s, s ≤ t

### Layer 3: Itô Isometry (Simple Processes)
- **MergedValueAtTime.lean** — Linearity of valueAtTime under partition merging
- **IsometryAt.lean** — E[(∫₀ᵗ H dW)²] = E[∫₀ᵗ H² ds] for simple H
- **IsometryTheorems.lean** — Full isometry for ItoProcess via L² limits

### Layer 4: Gaussian Moments & Quadratic Variation
- **ItoFormulaInfrastructure.lean** — E[X⁴]=3σ⁴ for Gaussian X;
  E[(ΔW)⁴]=3(Δt)²; E[((ΔW)²−Δt)²]=2(Δt)²;
  BM QV convergence: E[|Σ(ΔWᵢ)²−T|²] ≤ 2T²/n;
  weighted QV bound for adapted weights
- **QuarticBound.lean** — E[(∫σ dW)⁴] ≤ 3M⁴σ(t−s)² for bounded σ
- **QuadraticVariation.lean** — [X]_t = ∫₀ᵗ σ² ds; Σ(ΔXᵢ)² → [X]_t in L²
- **QVConvergence.lean** — Quantified L² bound: E[(Σ(ΔXᵢ)²−[X]_t)²] ≤ C/(n+1)
- **WeightedQVBound.lean** — Weighted compensated QV orthogonality and L² bound
- **ConditionalIsometry.lean** — Conditional Itô isometry (set-integral form);
  compensated squared SI orthogonality

### Layer 5: Kolmogorov-Chentsov & Path Continuity
- **KolmogorovChentsov/DyadicPartition.lean** — Dyadic partition infrastructure
- **KolmogorovChentsov/MomentToTail.lean** — Markov/moment tail bounds
- **KolmogorovChentsov/DyadicIncrement.lean** — Borel-Cantelli for dyadic increments
- **KolmogorovChentsov/ContinuousModification.lean** — KC theorem: continuous modification
- **AdaptedLimit.lean** — a.e.-equal → measurable upgrade under usual conditions
- **SIContinuity.lean** — Stochastic integral has continuous adapted modification
- **ProcessContinuity.lean** — Itô process has continuous modification

### Layer 6: Stochastic Integral Construction
- **StochasticIntegration.lean** — Full `ItoProcess` structure: process, drift,
  diffusion, BM, stoch_integral as L² limit of simple integrals; integral form
  X_t = X₀ + ∫μ ds + SI_t (a.e.)
- **L2LimitInfrastructure.lean** — L² convergence → set-integral convergence;
  martingale property preserved under L² limits
- **ProductL2Convergence.lean** — Product integral convergence
- **IteratedProductConvergence.lean** — Iterated product convergence on product spaces
- **ItoIntegralProperties.lean** — Itô integral martingale property via L² limits

### Layer 7: Itô Process Core & Remainder
- **ItoProcessCore.lean** — `ItoProcessCore` (minimal data) + split regularity
  packages (Construction, DriftRegularity, DiffusionRegularity, FiltrationCompatibility);
  reconstruction adapter `toItoProcess`
- **ItoRemainderDef.lean** — `itoRemainderCore`: M_t = f(t,X_t) − f(0,X₀) − ∫₀ᵗ[∂_tf + f'μ + ½f''σ²]ds
- **RemainderIntegrability.lean** — M_t and M_t² integrable under bounded drift/diffusion

### Layer 8: Itô Formula Proof
- **TaylorRemainder.lean** — C² Taylor remainder bound |R₂| ≤ C·h²
- **ItoFormulaDecomposition.lean** — Sub-lemmas: martingale orthogonality via
  conditional expectation; bilinear isometry E[S(t)·S(s)] = E[S(s)²];
  SI and process increment L² bounds
- **ItoFormulaProof.lean** (4161 lines) — Main proof:
  1. `siIncrementApprox`: partition-based SI approximation Σ f'_x(tᵢ,X_{tᵢ})·ΔSIᵢ
  2. Per-step telescoping: S1(time) + S2(drift) + S3(QV) + S4(Taylor remainder) + SI = Δg
  3. Error decomposition: siIncrementApprox − itoRemainder = E₁ + E₂ + E₃ − E₄
  4. L² convergence of each Eₖ → 0 (using uniform continuity, bounded drift,
     weighted QV convergence, Taylor remainder bounds)
  5. Martingale property of itoRemainder via L² limit of simple integral martingales

### Layer 9: Core Bridge
- **ItoFormulaCoreBridge.lean** — `ito_formula_core`: applies the proof to split
  `ItoProcessCore` + regularity packages via reconstruction adapter

## Additional Files
- **GronwallForSDE.lean** — Integral Grönwall inequality (for SDE uniqueness)

## Implementation Plan for Split Repo

Reproduce the full proof chain in streamlined form:
1. Foundation layer: filtrations, adapted processes, probability infrastructure
2. Brownian motion with Gaussian increment properties
3. Simple stochastic integrals with martingale property and Itô isometry
4. Full stochastic integral as L² limit of simple integrals
5. Gaussian moments, quartic bounds, QV convergence, weighted QV bounds
6. Kolmogorov-Chentsov continuous modification
7. Itô process definition with path continuity
8. Itô remainder definition and integrability
9. Error decomposition and L² convergence of all error terms
10. Martingale property via L² limit, yielding the full Itô formula
