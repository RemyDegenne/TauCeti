/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.PoissonEquation.Increment
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Moments of the martingale increments of a finite Markov chain

Let `κ` be a Markov kernel on a finite state space with transition matrix `P`, and `g` a real
function of the state. Along the chain, from every finite initial measure, the increments
`g (X (j + 1)) - (P g) (X j)` (`ProbabilityTheory.Kernel.poissonIncrement`) are martingale
differences (`MeasureTheory.Measure.condExp_poissonIncrement_markovChainLaw`). So they have mean
zero and are orthogonal, and the second moment of the `j`-th one is the mean of `Var[g; κ x]` under
the law of `X j`. This file states these facts for the path law. They need no stationary law.

## Main results

* `ProbabilityTheory.Kernel.integral_poissonIncrement_markovChainLaw`: the increments have mean
  zero.
* `ProbabilityTheory.Kernel.integral_sum_sub_eq_of_poisson`: for a solution of the Poisson equation
  the mean of the centred sum after a burn-in is the mean of the boundary term.
* `ProbabilityTheory.Kernel.integral_sq_sum_poissonIncrement_markovChainLaw`: the second moment of
  the sum of the first `n` increments is the mean of `∑_{j < n} Var[g; κ (X j)]`.
* `ProbabilityTheory.Kernel.integral_sq_sum_poissonIncrement_add_markovChainLaw`: the second moment
  of the sum of the increments at the times `B, …, B + n - 1`, through the laws of the states at
  these times.

## References

* M. I. Gordin, The central limit theorem for stationary processes, *Soviet Mathematics Doklady*
  10 (1969), 1174–1176.
-/

public section

open Finset MeasureTheory TauCeti.Probability
open scoped ENNReal Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) [IsFiniteMeasure ν]

/-- The martingale increments `g (X (j + 1)) - (P g) (X j)` of a finite chain have mean zero. -/
theorem integral_poissonIncrement_markovChainLaw [Finite S] (g : S → ℝ) (j : ℕ) :
    ∫ ω, κ.poissonIncrement g ω j ∂markovChainLaw ν κ = 0 := by
  rw [← integral_condExp (Filtration.piLE.le j), integral_congr_ae
    (Measure.condExp_poissonIncrement_markovChainLaw ν κ (measurable_of_finite g) j)]
  simp

/-- **The mean of a centred sum along a chain.** If `g` solves the Poisson equation
`g - P g = f - m`, then the mean of `∑_{j < n} (f (X (B + j)) - m)` is the mean of the boundary term
`g (X B) - g (X (B + n))`, from every finite initial measure and after every burn-in `B`. -/
theorem integral_sum_sub_eq_of_poisson [Fintype S] {f g : S → ℝ} {m : ℝ}
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m) (B n : ℕ) :
    ∫ ω, ∑ j ∈ range n, (f (ω (B + j)) - m) ∂markovChainLaw ν κ =
      ∫ ω, (g (ω B) - g (ω (B + n))) ∂markovChainLaw ν κ := by
  have hM (j : ℕ) : Integrable (fun ω ↦ κ.poissonIncrement g ω (B + j)) (markovChainLaw ν κ) :=
    (κ.memLp_top_poissonIncrement g (B + j) _).integrable le_top
  simp only [fun ω : ℕ → S ↦ κ.sum_range_sub_eq_of_poisson hg ω B n]
  rw [integral_add (integrable_finsetSum _ fun j _ ↦ hM j)
    ((memLp_top_comp_eval_eval (fun x y ↦ g x - g y) B (B + n) _).integrable le_top),
    integral_finsetSum _ fun j _ ↦ hM j,
    sum_eq_zero fun j _ ↦ κ.integral_poissonIncrement_markovChainLaw ν g (B + j), zero_add]

/-- **The second moment of the sum of the martingale increments of a chain.** The increments
`g (X (j + 1)) - (P g) (X j)` are orthogonal, and the second moment of the sum of the first `n` of
them is the mean of the summed variances of `g` under the rows `κ (X j)`. -/
theorem integral_sq_sum_poissonIncrement_markovChainLaw [Finite S] (g : S → ℝ) (n : ℕ) :
    ∫ ω, (∑ j ∈ range n, κ.poissonIncrement g ω j) ^ 2 ∂markovChainLaw ν κ =
      ∫ ω, ∑ j ∈ range n, Var[g; κ (ω j)] ∂markovChainLaw ν κ := by
  have hg : Measurable g := measurable_of_finite g
  have hD (j : ℕ) : MemLp (fun ω ↦ κ.poissonIncrement g ω j) 2 (markovChainLaw ν κ) :=
    (κ.memLp_top_poissonIncrement g j _).mono_exponent le_top
  rw [TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero
    (κ.stronglyMeasurable_piLE_poissonIncrement hg) hD
    (Measure.condExp_poissonIncrement_markovChainLaw ν κ hg) n,
    integral_finsetSum _ fun j _ ↦
      (memLp_top_comp_eval_eval (fun x _ ↦ Var[g; κ x]) j j _).integrable le_top]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← integral_condExp (Filtration.piLE.le j), integral_congr_ae
    (Measure.condExp_poissonIncrement_sq_markovChainLaw ν κ hg (hD j))]

/-- The second moment of the sum of the martingale increments at the times `B, …, B + n - 1` is the
sum of the means of `Var[g; κ x]` under the laws of the states at these times. -/
theorem integral_sq_sum_poissonIncrement_add_markovChainLaw [Finite S] (g : S → ℝ) (B n : ℕ) :
    ∫ ω, (∑ j ∈ range n, κ.poissonIncrement g ω (B + j)) ^ 2 ∂markovChainLaw ν κ =
      ∑ j ∈ range n, ∫ x, Var[g; κ x] ∂((κ ^ (B + j) : Kernel S S) ∘ₘ ν) := by
  -- Shift the path by `B`, so that the sum starts at time `0`.
  have hM : AEStronglyMeasurable (fun ω : ℕ → S ↦ (∑ j ∈ range n, κ.poissonIncrement g ω j) ^ 2)
      ((markovChainLaw ν κ).map (shift S)^[B]) :=
    (memLp_finsetSum _ fun j _ ↦ κ.memLp_top_poissonIncrement g j _).aestronglyMeasurable.pow 2
  have h := κ.integral_sq_sum_poissonIncrement_markovChainLaw ((κ ^ B : Kernel S S) ∘ₘ ν) g n
  rw [integral_finsetSum _ fun j _ ↦ (memLp_top_comp_eval_eval
      (fun x _ ↦ Var[g; κ x]) j j _).integrable le_top,
    ← Measure.markovChainLaw_map_shift_iterate ν κ B,
    integral_map (measurable_shift_iterate B).aemeasurable hM] at h
  simp only [poissonIncrement_shift_iterate, add_comm _ B] at h
  rw [h, Measure.markovChainLaw_map_shift_iterate ν κ B]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← integral_map (φ := fun ω : ℕ → S ↦ ω j) (f := fun x ↦ Var[g; κ x])
      (measurable_pi_apply j).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    Measure.markovChainLaw_map_eval, Measure.comp_assoc, ← Kernel.pow_add, add_comm j B]

end ProbabilityTheory.Kernel
