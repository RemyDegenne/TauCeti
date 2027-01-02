/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Integral
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.StrongLaw

/-!
# Change of measure between the laws of independent observations

Let `P` be a probability measure and `Q` a σ-finite measure on `X`, with `P ≪ Q` and a
`P`-integrable log-likelihood ratio `log (dP/dQ)`. By the weak law of large numbers, under the law
`P ^ n` of `n` independent observations the normalized log-likelihood ratio
`n⁻¹ log (dP ^ n/dQ ^ n)` converges in probability to the relative entropy `∫ log (dP/dQ) dP`. No
further moment of the log-likelihood ratio is needed.

Hence, for a real number `r` above the relative entropy, `dP ^ n/dQ ^ n ≤ exp (n r)` outside a set
whose probability under `P ^ n` tends to `0`. An event of probability at least `δ > 0` under `P ^ n`
then has measure at least `exp (-(n r))` under `Q ^ n`, for all `n` larger than a threshold which
does not depend on the event. The same holds for a function with values in `[0, 1]` and its
integrals, as is needed for randomized tests.

The relative entropy is `MeasureTheory.Measure.klIntegral P Q`, the integral of the log-likelihood
ratio, with the value `⊤` if `P ≪ Q` fails or the log-likelihood ratio is not integrable. It is
`InformationTheory.klDiv P Q` if `P` and `Q` have the same finite mass.

## Main statements

* `TauCeti.Probability.tendstoInProbability_inv_mul_llr_pi`: the normalized log-likelihood ratio
  of `n` independent observations converges in probability to the relative entropy.
* `TauCeti.Probability.tendsto_measure_pi_exp_mul_lt_rnDeriv`: the probability under `P ^ n` that
  `dP ^ n/dQ ^ n` exceeds `exp (n r)` tends to `0`, for `r` above the relative entropy.
* `TauCeti.Probability.eventually_exp_neg_mul_le_lintegral_pi`: the lower bound `exp (-(n r))` for
  the integral under `Q ^ n` of every function with values in `[0, 1]` and integral at least `δ`
  under `P ^ n`.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Lemma 14.9 and Theorem 14.10 (numbering of the prepublication version of
  16 August 2024).

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/Probability/LargeDeviations/ChangeOfMeasure.lean`, declaration
`ProbabilityTheory.exists_pi_le_smul_pi_add`. There the change of measure is an inequality between
measures; here it is integrated against a function, and the convergence in probability of the
normalized log-likelihood ratio is a separate statement.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal

namespace TauCeti.Probability

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P] [SigmaFinite Q]

/-- **The weak law of large numbers for the log-likelihood ratio.** Let `P` be a probability measure
and `Q` a σ-finite measure, with `P ≪ Q` and a `P`-integrable log-likelihood ratio. Under the law of
`n` independent observations from `P`, the log-likelihood ratio of the `n`-fold products of `P` and
`Q`, divided by `n`, converges in probability to `∫ log (dP/dQ) dP`. -/
theorem tendstoInProbability_inv_mul_llr_pi (hPQ : P ≪ Q) (hint : Integrable (llr P Q) P) :
    TendstoInProbability (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun n x ↦ (n : ℝ)⁻¹ *
        llr (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) x)
      atTop (∫ x, llr P Q x ∂P) := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦
    (tendstoInProbability_iff_dist.1 (tendstoInProbability_sampleMean_pi P hint) ε hε).congr
      fun n ↦ measure_congr ?_
  filter_upwards [llr_pi_ae_eq (μ := fun _ : Fin n ↦ P) (ν := fun _ ↦ Q) fun _ ↦ hPQ] with x hx
  simp only [hx, smul_eq_mul]

/-- Let `P` be a probability measure and `Q` a σ-finite measure. For a real number `r` larger than
the relative entropy `klIntegral P Q`, the probability that the density of the `n`-fold product of
`P` with respect to the `n`-fold product of `Q` exceeds `exp (n r)`, under the law of `n`
independent observations from `P`, tends to `0`. -/
theorem tendsto_measure_pi_exp_mul_lt_rnDeriv {r : ℝ} (hr : klIntegral P Q < r) :
    Tendsto (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ P)
      {x | ENNReal.ofReal (Real.exp (n * r)) <
        (Measure.pi fun _ : Fin n ↦ P).rnDeriv (Measure.pi fun _ ↦ Q) x}) atTop (𝓝 0) := by
  obtain ⟨hPQ, hint⟩ := klIntegral_ne_top_iff.1 (hr.trans (EReal.coe_lt_top r)).ne
  rw [klIntegral_of_ac_of_integrable hPQ hint, EReal.coe_lt_coe_iff] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInProbability_iff_dist.1 (tendstoInProbability_inv_mul_llr_pi hPQ hint) _
      (sub_pos.2 hr)) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hac : (Measure.pi fun _ : Fin n ↦ P) ≪ Measure.pi fun _ ↦ Q := .pi fun _ ↦ hPQ
  refine measure_mono_ae ?_
  filter_upwards [toReal_rnDeriv_pos hac, hac.ae_le
    (rnDeriv_ne_top (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ ↦ Q))] with x hpos htop hx
  -- On this event, `n r` is at most the log-likelihood ratio.
  have hle : n * r ≤ llr (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ ↦ Q) x := by
    rw [llr_def, Real.le_log_iff_exp_le hpos]
    exact ((ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_nonneg _) htop).1 hx).le
  rw [← le_inv_mul_iff₀ (Nat.cast_pos.2 hn)] at hle
  exact (sub_le_sub_right hle _).trans (le_abs_self _)

/-- **Change of measure for independent observations.** Let `P` be a probability measure, `Q` a
σ-finite measure, `r` a real number larger than the relative entropy `klIntegral P Q` and `δ > 0`.
For all large `n`, every function on samples of size `n` which is at most `1` almost everywhere, and
whose integral under the `n`-fold product of `P` is at least `δ`, has integral at least
`exp (-(n r))` under the `n`-fold product of `Q`. The function need not be measurable, and `n` is
large uniformly in the function. -/
theorem eventually_exp_neg_mul_le_lintegral_pi {r : ℝ} (hr : klIntegral P Q < r) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → X) → ℝ≥0∞, (∀ᵐ x ∂Measure.pi fun _ ↦ P, f x ≤ 1) →
      δ ≤ ∫⁻ x, f x ∂(Measure.pi fun _ ↦ P) →
        ENNReal.ofReal (Real.exp (-(n * r))) ≤ ∫⁻ x, f x ∂(Measure.pi fun _ ↦ Q) := by
  obtain ⟨t, hPt, htr⟩ := EReal.lt_iff_exists_real_btwn.1 hr
  have hPQ : P ≪ Q := (klIntegral_ne_top_iff.1 (hr.trans (EReal.coe_lt_top r)).ne).1
  have hδ' : 0 < δ / 2 := ENNReal.half_pos hδ
  have hexp : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(n * (r - t))))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (EReal.coe_lt_coe_iff.1 htr))))
  -- The probability that the density exceeds `exp (n t)` and the factor `exp (-(n (r - t)))` are
  -- at most `δ / 2` for large `n`.
  filter_upwards [(tendsto_measure_pi_exp_mul_lt_rnDeriv hPt).eventually_le_const hδ',
    hexp.eventually_le_const hδ'] with n hB hn f hf hδf
  set Pn := Measure.pi fun _ : Fin n ↦ P
  set Qn := Measure.pi fun _ : Fin n ↦ Q
  set B := {x | ENNReal.ofReal (Real.exp (n * t)) < Pn.rnDeriv Qn x}
  have hδ_top : δ ≠ ∞ := ((hδf.trans (lintegral_mono_ae hf)).trans_lt (by simp)).ne
  have hδ_le : δ / 2 ≤ ENNReal.ofReal (Real.exp (n * t)) * ∫⁻ x, f x ∂Qn := by
    rw [← ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hδ_top two_ne_zero), ENNReal.add_halves]
    calc δ ≤ ∫⁻ x, f x ∂(ENNReal.ofReal (Real.exp (n * t)) • Qn + Pn.restrict B) :=
          hδf.trans (lintegral_mono' (le_smul_add_restrict_lt_rnDeriv (.pi fun _ ↦ hPQ) _) le_rfl)
      _ = ENNReal.ofReal (Real.exp (n * t)) * ∫⁻ x, f x ∂Qn + ∫⁻ x in B, f x ∂Pn := by
          rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      _ ≤ ENNReal.ofReal (Real.exp (n * t)) * ∫⁻ x, f x ∂Qn + δ / 2 := by
          gcongr
          exact (lintegral_mono_ae (ae_restrict_of_ae hf)).trans (by simpa using hB)
  calc ENNReal.ofReal (Real.exp (-(n * r)))
      = ENNReal.ofReal (Real.exp (-(n * t))) * ENNReal.ofReal (Real.exp (-(n * (r - t)))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        ring_nf
    _ ≤ ENNReal.ofReal (Real.exp (-(n * t))) *
        (ENNReal.ofReal (Real.exp (n * t)) * ∫⁻ x, f x ∂Qn) := by
        gcongr
        exact hn.trans hδ_le
    _ = ∫⁻ x, f x ∂Qn := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        simp

end TauCeti.Probability
