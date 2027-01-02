/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Statistics.Experiments.Tests
import TauCeti.InformationTheory.KullbackLeibler.Integral
import TauCeti.Probability.LargeDeviations.ChangeOfMeasure

/-!
# The strong converse of Stein's lemma

Consider `n` independent observations with law `P` (null hypothesis) or `Q` (alternative), and
randomized tests `φ` whose type I error `∫ φ dP ^ n` is at most a fixed `ε < 1`. For every `E`
larger than the relative entropy `klDiv P Q`, and for all large `n`, the type II error
`∫ (1 - φ) dQ ^ n` of every such test is at least `exp (-(n E))`. The type II error cannot decay at
an exponential rate above `klDiv P Q`, whatever the level `ε < 1`. This is the *strong* converse: in
the weak converse, the bound on the rate degrades with the level.

The threshold on `n` does not depend on the test. The only assumption on the log-likelihood ratio is
the finiteness of `klDiv P Q`. The level `ε = 1` is excluded, since the test that always rejects has
type I error `1` and type II error `0`.

## Main statements

* `TauCeti.exp_neg_mul_le_typeII_of_klDiv_lt`: the strong converse, for randomized tests.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Lemma 14.9, Theorem 14.10 and the strong converse in the proof of Theorem 14.14
  (numbering of the prepublication version of 16 August 2024).
-/

public section

open Filter InformationTheory MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- **The strong converse of Stein's lemma.** Let `P` and `Q` be probability measures, `ε < 1` and
`klDiv P Q < E`. For all large `n`, every randomized test `φ` on samples of size `n` whose type I
error `∫ φ dP ^ n` is at most `ε` has type II error `∫ (1 - φ) dQ ^ n` at least `exp (-(n E))`. -/
theorem exp_neg_mul_le_typeII_of_klDiv_lt {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (hε : ε < 1) {E : ℝ≥0}
    (hE : klDiv P Q < E) :
    ∀ᶠ n : ℕ in atTop, ∀ φ : (Fin n → X) → ℝ, IsStatisticalTest φ →
      ∫ x, φ x ∂(Measure.pi fun _ : Fin n ↦ P) ≤ ε →
        Real.exp (-(n * (E : ℝ))) ≤ ∫ x, (1 - φ x) ∂(Measure.pi fun _ : Fin n ↦ Q) := by
  have hE' : P.klIntegral Q < (E : ℝ) := by
    rw [Measure.klIntegral_eq_klDiv (by simp), ← EReal.coe_nnreal_eq_coe_real]
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hE
  filter_upwards [Probability.eventually_exp_neg_mul_le_lintegral_pi hE'
    (ENNReal.ofReal_pos.2 (sub_pos.2 hε)).ne'] with n hn φ hφ hφε
  have hψ := hφ.one_sub
  have hint (R : Measure (Fin n → X)) [IsFiniteMeasure R] :
      ∫⁻ x, ENNReal.ofReal (1 - φ x) ∂R = ENNReal.ofReal (∫ x, (1 - φ x) ∂R) :=
    (ofReal_integral_eq_lintegral_ofReal (hψ.integrable R) (ae_of_all _ hψ.nonneg)).symm
  have h := hn (fun x ↦ ENNReal.ofReal (1 - φ x))
    (ae_of_all _ fun x ↦ ENNReal.ofReal_le_one.2 (hψ.le_one x)) (by
      rw [hint, hφ.integral_one_sub]
      gcongr)
  rwa [hint, ENNReal.ofReal_le_ofReal_iff (integral_nonneg hψ.nonneg)] at h

end TauCeti
