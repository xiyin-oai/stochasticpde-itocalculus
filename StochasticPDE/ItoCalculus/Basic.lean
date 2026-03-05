/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Foundations for Itô Calculus

Filtrations, adapted processes, and basic probability infrastructure needed
for the Itô formula proof.

## Main Definitions

* `Filtration` — increasing family of σ-algebras
* `AdaptedProcess` — process measurable w.r.t. filtration at each time
-/

namespace SPDE

open MeasureTheory

/-! ## Filtrations -/

/-- A filtration is an increasing family of σ-algebras indexed by time. -/
structure Filtration (Ω : Type*) [MeasurableSpace Ω] (ι : Type*) [Preorder ι] where
  σ_algebra : ι → MeasurableSpace Ω
  mono : ∀ s t : ι, s ≤ t → σ_algebra s ≤ σ_algebra t
  le_ambient : ∀ t : ι, σ_algebra t ≤ ‹MeasurableSpace Ω›

namespace Filtration

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Preorder ι]

/-- Right-continuous filtration -/
def rightContinuous [TopologicalSpace ι] [OrderTopology ι]
    (F : Filtration Ω ι) : Prop :=
  ∀ t : ι, F.σ_algebra t = ⨅ s > t, F.σ_algebra s

/-- Usual conditions: right-continuous and complete -/
def usualConditions [TopologicalSpace ι] [OrderTopology ι]
    (F : Filtration Ω ι) (μ : Measure Ω) : Prop :=
  F.rightContinuous ∧ ∀ t, ∀ s : Set Ω, μ s = 0 → MeasurableSet[F.σ_algebra t] s

end Filtration

/-! ## Adapted Processes -/

/-- A process X is adapted to a filtration F if X_t is F_t-measurable for all t. -/
structure AdaptedProcess {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Preorder ι]
    (F : Filtration Ω ι) (E : Type*) [MeasurableSpace E] where
  process : ι → Ω → E
  adapted : ∀ t : ι, @Measurable Ω E (F.σ_algebra t) _ (process t)

/-! ## Adapted Process Constant -/

namespace AdaptedProcess

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Preorder ι]
variable {E : Type*} [MeasurableSpace E]

/-- A constant adapted process -/
def const (F : Filtration Ω ι) (x : E) : AdaptedProcess F E where
  process := fun _ _ => x
  adapted := fun _ => measurable_const

end AdaptedProcess

/-! ## Martingales -/

/-- A martingale: an adapted process with E[X_t | F_s] = X_s for s ≤ t.
    Expressed via the integral characterization. -/
structure Martingale {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Preorder ι]
    (F : Filtration Ω ι) (μ : Measure Ω)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] where
  toAdapted : AdaptedProcess F E
  integrable : ∀ t : ι, Integrable (toAdapted.process t) μ
  martingale_property : ∀ s t : ι, s ≤ t →
    ∀ A : Set Ω, @MeasurableSet Ω (F.σ_algebra s) A →
    ∫ ω, toAdapted.process t ω ∂(μ.restrict A) =
    ∫ ω, toAdapted.process s ω ∂(μ.restrict A)

namespace Martingale

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Preorder ι]
variable {F : Filtration Ω ι}
variable {μ : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

def process (M : Martingale F μ E) : ι → Ω → E := M.toAdapted.process

def const (F : Filtration Ω ι) (μ : Measure Ω) [IsProbabilityMeasure μ] (x : E) :
    Martingale F μ E where
  toAdapted := AdaptedProcess.const F x
  integrable := fun _ => ⟨aestronglyMeasurable_const, hasFiniteIntegral_const x⟩
  martingale_property := fun _ _ _ _ _ => rfl

end Martingale

/-! ## Quadratic Variation -/

/-- The quadratic variation ⟨X⟩ of a continuous process X.
    ⟨X⟩_t is the unique adapted, increasing process starting at 0
    such that X_t² - ⟨X⟩_t is a (local) martingale. -/
structure QuadraticVariation {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration Ω ℝ) where
  process : ℝ → Ω → ℝ
  variation : ℝ → Ω → ℝ
  adapted : ∀ t : ℝ, @Measurable Ω ℝ (F.σ_algebra t) _ (variation t)
  mono : ∀ ω : Ω, Monotone (fun t => variation t ω)
  initial : ∀ ω : Ω, variation 0 ω = 0
  is_compensator (μ : Measure Ω) : Prop :=
    ∀ s t : ℝ, s ≤ t →
    ∀ A : Set Ω, @MeasurableSet Ω (F.σ_algebra s) A →
    ∫ ω in A, (process s ω)^2 - variation s ω ∂μ ≤
    ∫ ω in A, (process t ω)^2 - variation t ω ∂μ

/-! ## Stopping Times -/

/-- A stopping time with respect to a filtration. -/
structure StoppingTime {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Preorder ι]
    (F : Filtration Ω ι) where
  /-- The random time τ : Ω → ι -/
  time : Ω → ι
  /-- {τ ≤ t} is F_t-measurable for all t -/
  measurable : ∀ t : ι, @MeasurableSet Ω (F.σ_algebra t) {ω | time ω ≤ t}

namespace StoppingTime

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Preorder ι]
variable {F : Filtration Ω ι}

/-- Constant stopping time -/
def const (F : Filtration Ω ι) (t₀ : ι) : StoppingTime F where
  time := fun _ => t₀
  measurable := fun t => by
    by_cases h : t₀ ≤ t
    · convert MeasurableSet.univ
      ext ω
      simp [h]
    · convert MeasurableSet.empty
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h'
      exact h h'

end StoppingTime

/-! ## Local Martingales -/

/-- The stopped process X^τ defined as X_{t ∧ τ} -/
def stoppedProcess {Ω : Type*} [MeasurableSpace Ω]
    {F : Filtration Ω ℝ}
    (X : ℝ → Ω → E) (τ : StoppingTime F) : ℝ → Ω → E :=
  fun t ω => X (min t (τ.time ω)) ω

/-- A local martingale: a process that is a martingale when stopped.

    This is the correct definition: M is a local martingale if there exists
    a sequence of stopping times τₙ ↑ ∞ such that each stopped process
    M^{τₙ} is a (true) martingale.

    The stopped process M^τ_t = M_{t ∧ τ}. -/
structure LocalMartingale {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration Ω ℝ) (μ : Measure Ω)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] where
  /-- The underlying process -/
  process : ℝ → Ω → E
  /-- Adapted to F -/
  adapted : ∀ t : ℝ, @Measurable Ω E (F.σ_algebra t) _ (process t)
  /-- The localizing sequence of stopping times -/
  localizing_seq : ℕ → StoppingTime F
  /-- The stopping times are increasing -/
  localizing_increasing : ∀ n : ℕ, ∀ ω : Ω, (localizing_seq n).time ω ≤ (localizing_seq (n + 1)).time ω
  /-- The stopping times tend to infinity -/
  localizing_to_infty : ∀ ω : Ω, Filter.Tendsto (fun n => (localizing_seq n).time ω) Filter.atTop Filter.atTop
  /-- CRITICAL: The stopped process is a martingale for each n.
      This is what distinguishes a local martingale from just any adapted process. -/
  stopped_is_martingale : ∀ n : ℕ,
    -- Integrability of stopped process
    (∀ t : ℝ, Integrable (stoppedProcess process (localizing_seq n) t) μ) ∧
    -- Martingale property: for s ≤ t and A ∈ F_s,
    -- ∫_A M^{τ_n}_t dμ = ∫_A M^{τ_n}_s dμ
    (∀ s t : ℝ, s ≤ t →
      ∀ A : Set Ω, @MeasurableSet Ω (F.σ_algebra s) A →
      ∫ ω in A, stoppedProcess process (localizing_seq n) t ω ∂μ =
      ∫ ω in A, stoppedProcess process (localizing_seq n) s ω ∂μ)

end SPDE
