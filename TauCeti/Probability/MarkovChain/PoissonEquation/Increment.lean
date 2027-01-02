/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.Process.Markov.Chain
public import TauCeti.Probability.Process.PathLaw.ProcessShift
public import Mathlib.Probability.Martingale.Centering
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# The martingale of the Poisson equation of a Markov chain

Let `κ` be a Markov kernel on a measurable space and `g` a real function of the state. Write
`κ g` for the function `x ↦ ∫ y, g y ∂κ x`, which is `P g` for the transition matrix `P` of a chain
on a finite space. The increment of `g` at time `j` along a path `ω` is

  `κ.poissonIncrement g ω j = g (ω (j + 1)) - (κ g) (ω j)`.

If `g` solves the Poisson equation `g - κ g = f - m` for a constant `m`, then along every path the
centred sum of `f` over `n` consecutive times is the sum of the increments at these times plus a
boundary term with two values of `g`.

For the chain `X` started from a finite measure, the increments of a measurable `g` are martingale
differences for the history filtration. If they are integrable, their sums are a martingale. If
`g (X n)` is integrable for every `n`, then `g (X 0)` plus this martingale is the martingale part of
the process `n ↦ g (X n)` in its Doob decomposition. The conditional second moment of a
square-integrable increment at time `j` is the variance of `g` under the row `κ (X j)`. The chain
needs no invariant measure.

## Main definitions

* `ProbabilityTheory.Kernel.poissonIncrement`: the increment `g (ω (j + 1)) - (κ g) (ω j)`.

## Main results

* `ProbabilityTheory.Kernel.sum_range_sub_eq_sum_poissonIncrement_add`: the decomposition of the
  centred sums of `f` along a path. `ProbabilityTheory.Kernel.sum_range_sub_eq_of_poisson` is the
  same for a finite space and the Poisson equation `g - P g = f - m` of the transition matrix.
* `MeasureTheory.Measure.condExp_poissonIncrement_markovChainLaw`: the increments are martingale
  differences.
* `MeasureTheory.Measure.condExp_poissonIncrement_sq_markovChainLaw`: their conditional second
  moments.
* `MeasureTheory.Measure.martingale_sum_poissonIncrement`: their sums are a
  martingale.
* `MeasureTheory.Measure.martingalePart_comp_eval_markovChainLaw`: the martingale part of
  `n ↦ g (X n)`.

## References

* S. Meyn and R. L. Tweedie, *Markov chains and stochastic stability*, 2nd edition, Cambridge
  University Press, 2009, Chapter 17.
* M. I. Gordin, The central limit theorem for stationary processes, *Soviet Mathematics Doklady*
  10 (1969), 1174–1176.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore
contributors: file `LMLExplore/Probability/MarkovChain/Poisson.lean`, declarations
`ProbabilityTheory.Kernel.sum_sub_eq_add_sum_sub_integralCLM` and
`MeasureTheory.Measure.martingale_sum_sub_integralCLM`. They are stated there for bounded
measurable functions; here the increments are only assumed integrable. The conditional second moment
and the martingale part are not in that file.
-/

public section

open Filter Finset MeasureTheory TauCeti.Probability
open scoped ENNReal Matrix

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-! ### The increments along a path -/

/-- The increment `g (ω (j + 1)) - ∫ y, g y ∂κ (ω j)` of a real function `g` of the state at time
`j` along the path `ω`: the value of `g` at the next state minus its mean under the transition from
the current state. -/
noncomputable def poissonIncrement (κ : Kernel α α) (g : α → ℝ) (ω : ℕ → α) (j : ℕ) : ℝ :=
  g (ω (j + 1)) - ∫ y, g y ∂κ (ω j)

theorem poissonIncrement_def (κ : Kernel α α) (g : α → ℝ) (ω : ℕ → α) (j : ℕ) :
    κ.poissonIncrement g ω j = g (ω (j + 1)) - ∫ y, g y ∂κ (ω j) :=
  (rfl)

/-- On a finite space the increment is `g (ω (j + 1)) - (P g) (ω j)`, where `P` is the transition
matrix. -/
theorem poissonIncrement_eq_sub_transitionMatrix_mulVec {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsFiniteKernel κ] (g : S → ℝ) (ω : ℕ → S)
    (j : ℕ) :
    κ.poissonIncrement g ω j = g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j) := by
  rw [poissonIncrement_def, transitionMatrix_mulVec]

/-- The increments of a constant function vanish. -/
@[simp]
theorem poissonIncrement_const (κ : Kernel α α) [IsMarkovKernel κ] (c : ℝ) (ω : ℕ → α) (j : ℕ) :
    κ.poissonIncrement (fun _ ↦ c) ω j = 0 := by
  simp [poissonIncrement_def]

/-- The increments along the path shifted by `B` are those of the path from time `B` on. -/
@[simp]
theorem poissonIncrement_shift_iterate (κ : Kernel α α) (g : α → ℝ) (B : ℕ) (ω : ℕ → α) (j : ℕ) :
    κ.poissonIncrement g ((shift α)^[B] ω) j = κ.poissonIncrement g ω (j + B) := by
  simp only [poissonIncrement_def, shift_iterate_apply, add_right_comm]

/-- **The decomposition of the Poisson equation along a path.** If `g - κ g = f - m` for a constant
`m`, then along every path the centred sum of `f` over the times `B, …, B + n - 1` is the sum of the
increments of `g` at these times plus the boundary term `g (ω B) - g (ω (B + n))`. -/
theorem sum_range_sub_eq_sum_poissonIncrement_add (κ : Kernel α α) {f g : α → ℝ} {m : ℝ}
    (hg : ∀ x, g x - ∫ y, g y ∂κ x = f x - m) (ω : ℕ → α) (B n : ℕ) :
    ∑ j ∈ range n, (f (ω (B + j)) - m) =
      ∑ j ∈ range n, κ.poissonIncrement g ω (B + j) + (g (ω B) - g (ω (B + n))) := by
  have h := sum_range_sub' (fun j ↦ g (ω (B + j))) n
  rw [add_zero] at h
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← hg, poissonIncrement_def, add_assoc]
  ring

/-- **Telescoping by the Poisson equation** on a finite space. If `g - P g = f - m` for the
transition matrix `P` and a constant `m`, then along every path the centred sum of `f` over the
times `B, …, B + n - 1` is the sum of the increments of `g` at these times plus the boundary term
`g (ω B) - g (ω (B + n))`. -/
theorem sum_range_sub_eq_of_poisson {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsFiniteKernel κ] {f g : S → ℝ} {m : ℝ}
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m) (ω : ℕ → S) (B n : ℕ) :
    ∑ j ∈ range n, (f (ω (B + j)) - m) =
      ∑ j ∈ range n, κ.poissonIncrement g ω (B + j) + (g (ω B) - g (ω (B + n))) :=
  κ.sum_range_sub_eq_sum_poissonIncrement_add
    (fun x ↦ by rw [← hg, transitionMatrix_mulVec]) ω B n

/-- The increment at time `j` of a measurable function is known at time `j + 1`. -/
theorem stronglyMeasurable_piLE_poissonIncrement (κ : Kernel α α) {g : α → ℝ} (hg : Measurable g)
    (j : ℕ) :
    StronglyMeasurable[Filtration.piLE (j + 1)] fun ω : ℕ → α ↦ κ.poissonIncrement g ω j := by
  simp only [poissonIncrement_def]
  have hj : Measurable[Filtration.piLE (j + 1)] fun ω : ℕ → α ↦ ω j :=
    (Filtration.adapted_piLE j).mono (Filtration.piLE.mono j.le_succ) le_rfl
  exact ((hg.comp (Filtration.adapted_piLE (j + 1))).sub
    (hg.stronglyMeasurable.integral_kernel.measurable.comp hj)).stronglyMeasurable

/-- On a finite space the increments are bounded. -/
theorem memLp_top_poissonIncrement {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) (g : S → ℝ) (j : ℕ) (μ : Measure (ℕ → S)) :
    MemLp (fun ω ↦ κ.poissonIncrement g ω j) ⊤ μ := by
  simpa only [poissonIncrement_def] using
    memLp_top_comp_eval_eval (fun x y ↦ g y - ∫ z, g z ∂κ x) j (j + 1) μ

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

open ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α)
  [IsMarkovKernel κ] {g : α → ℝ}

/-! ### The increments of the chain -/

/-- Given the history up to time `j`, the mean of `g (X (j + 1))` is that of `g` under `κ (X j)`. -/
private theorem condExp_comp_eval_succ (hg : Measurable g) {j : ℕ}
    (hgi : Integrable (fun ω ↦ g (ω (j + 1))) (markovChainLaw ν κ)) :
    (markovChainLaw ν κ)[fun ω ↦ g (ω (j + 1)) | Filtration.piLE j]
      =ᵐ[markovChainLaw ν κ] fun ω ↦ ∫ y, g y ∂κ (ω j) :=
  condExp_comp_eval_eval_succ_markovChainLaw ν κ j (F := fun _ y ↦ g y)
    (hg.comp measurable_snd) hgi

/-- If `g (X (j + 1))` is in `L^p`, `1 ≤ p`, so is the increment of `g` at time `j`. -/
theorem memLp_poissonIncrement_markovChainLaw (hg : Measurable g) {p : ℝ≥0∞} (hp : 1 ≤ p) {j : ℕ}
    (hgp : MemLp (fun ω ↦ g (ω (j + 1))) p (markovChainLaw ν κ)) :
    MemLp (fun ω ↦ κ.poissonIncrement g ω j) p (markovChainLaw ν κ) := by
  -- The mean of `g` under `κ (X j)` is a conditional mean of `g (X (j + 1))`.
  refine (hgp.sub (hgp.condExp (m := Filtration.piLE j) hp)).ae_eq ?_
  filter_upwards [condExp_comp_eval_succ ν κ hg (hgp.integrable hp)] with ω hω
  rw [Kernel.poissonIncrement_def, Pi.sub_apply, hω]

/-- **The increments are martingale differences.** For the chain started from a finite measure and
a measurable `g`, the increment at time `j` has conditional mean zero given the history up to time
`j`. -/
theorem condExp_poissonIncrement_markovChainLaw (hg : Measurable g) (j : ℕ) :
    (markovChainLaw ν κ)[fun ω ↦ κ.poissonIncrement g ω j | Filtration.piLE j]
      =ᵐ[markovChainLaw ν κ] 0 := by
  by_cases hi : Integrable (fun ω ↦ κ.poissonIncrement g ω j) (markovChainLaw ν κ)
  · simp only [Kernel.poissonIncrement_def] at hi ⊢
    refine (condExp_comp_eval_eval_succ_markovChainLaw ν κ j
      (F := fun x y ↦ g y - ∫ z, g z ∂κ x) ((hg.comp measurable_snd).sub
        (hg.stronglyMeasurable.integral_kernel.measurable.comp measurable_fst)) hi).trans
      (ae_of_all _ fun ω ↦ ?_)
    -- The mean of `g - c` is that of `g` minus `c`, or both are `0` if `g` is not integrable.
    by_cases h : Integrable g (κ (ω j))
    · simp [integral_sub h (integrable_const _)]
    · exact integral_undef fun h' ↦ h (by
        simpa only [sub_eq_add_neg, integrable_add_const_iff] using h')
  · rw [condExp_of_not_integrable hi]

/-- **The conditional second moments of the increments.** For the chain started from a finite
measure and a measurable `g` whose increment at time `j` is square-integrable, the conditional
second moment of this increment given the history up to time `j` is the variance of `g` under the
row `κ (X j)`. -/
theorem condExp_poissonIncrement_sq_markovChainLaw (hg : Measurable g) {j : ℕ}
    (hD : MemLp (fun ω ↦ κ.poissonIncrement g ω j) 2 (markovChainLaw ν κ)) :
    (markovChainLaw ν κ)[fun ω ↦ κ.poissonIncrement g ω j ^ 2 | Filtration.piLE j]
      =ᵐ[markovChainLaw ν κ] fun ω ↦ Var[g; κ (ω j)] := by
  have h := hD.integrable_sq
  simp only [Kernel.poissonIncrement_def, variance_eq_integral hg.aemeasurable] at h ⊢
  exact condExp_comp_eval_eval_succ_markovChainLaw ν κ j
    (F := fun x y ↦ (g y - ∫ z, g z ∂κ x) ^ 2) (((hg.comp measurable_snd).sub
      (hg.stronglyMeasurable.integral_kernel.measurable.comp measurable_fst)).pow_const 2) h

/-! ### The martingale -/

/-- **The martingale of the Poisson equation.** For the chain started from a finite measure and a
measurable `g` with integrable increments, as when every `g (X (j + 1))` is integrable
(`MeasureTheory.Measure.memLp_poissonIncrement_markovChainLaw`), the sums
`∑_{j < n} (g (X (j + 1)) - (κ g) (X j))` are a martingale for the history filtration. -/
theorem martingale_sum_poissonIncrement (hg : Measurable g)
    (hD : ∀ j, Integrable (fun ω ↦ κ.poissonIncrement g ω j) (markovChainLaw ν κ)) :
    Martingale (fun n ω ↦ ∑ j ∈ range n, κ.poissonIncrement g ω j) Filtration.piLE
      (markovChainLaw ν κ) :=
  TauCeti.MeasureTheory.martingale_sum_range (κ.stronglyMeasurable_piLE_poissonIncrement hg) hD
    (condExp_poissonIncrement_markovChainLaw ν κ hg)

/-- **The martingale part of a function along a Markov chain.** For the chain started from a finite
measure and a measurable `g` with `g (X n)` integrable for every `n`, the martingale part of the
process `n ↦ g (X n)` in its Doob decomposition is `g (X 0)` plus the sum of the increments
`g (X (j + 1)) - (κ g) (X j)` before time `n`. -/
theorem martingalePart_comp_eval_markovChainLaw (hg : Measurable g)
    (hgi : ∀ n, Integrable (fun ω ↦ g (ω n)) (markovChainLaw ν κ)) (n : ℕ) :
    martingalePart (fun n (ω : ℕ → α) ↦ g (ω n)) Filtration.piLE (markovChainLaw ν κ) n
      =ᵐ[markovChainLaw ν κ] fun ω ↦ g (ω 0) + ∑ j ∈ range n, κ.poissonIncrement g ω j := by
  have hstep (j : ℕ) : (markovChainLaw ν κ)[(fun ω : ℕ → α ↦ g (ω (j + 1))) - fun ω ↦ g (ω j) |
      Filtration.piLE j] =ᵐ[markovChainLaw ν κ]
        fun ω ↦ g (ω (j + 1)) - g (ω j) - κ.poissonIncrement g ω j := by
    have hj : (markovChainLaw ν κ)[fun ω ↦ g (ω j) | Filtration.piLE j] = fun ω ↦ g (ω j) :=
      condExp_of_stronglyMeasurable (Filtration.piLE.le j)
        (hg.comp (Filtration.adapted_piLE j)).stronglyMeasurable (hgi j)
    filter_upwards [condExp_sub (hgi (j + 1)) (hgi j) (Filtration.piLE j),
      condExp_comp_eval_succ ν κ hg (hgi (j + 1))] with ω h₁ h₂
    rw [h₁, Pi.sub_apply, h₂, hj, Kernel.poissonIncrement_def]
    ring
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  simp only [martingalePart_eq_sum, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, hω,
    sub_sub_cancel]

end MeasureTheory.Measure
