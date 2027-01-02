/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Probability.LargeDeviations.Chernoff
import TauCeti.Probability.LargeDeviations.Cramer.LowerBound
import TauCeti.Probability.LargeDeviations.Cramer.UpperBound

/-!
# Cramér's theorem on the real line and the tail limit

Let `ν` be a probability law on `ℝ` and let `M_n` be the mean of `n + 1` independent observations
from `ν`, with law `ν.sampleMeanLaw n`. With no moment assumption, the laws of `M_n` satisfy the
large deviation principle at the inverse speed `(n + 1)⁻¹` with the Cramér rate
`I = legendreRate ν.logMGF`, which is convex. This is proved for every measure of total mass at most
`1`. The rate need not be good: for the Cauchy law it is identically `0`.

If `ν` is integrable, then for every `x` that is at least the mean, the upper tail has an exact
exponential rate: `(n + 1)⁻¹ log P(M_n ≥ x) → -I x`. The half-line `[x, ∞)` is closed, so the
principle gives the upper bound only. For the lower bound there are two cases.

* If `I` is finite at some point beyond `x`, then `inf_{y > x} I y ≤ I x` as `I` is convex, and the
  bound for the open half-line `(x, ∞)` is enough.
* Otherwise `ν` has no mass beyond `x`, by Chernoff's bound for one observation. Then `x` is an
  essential upper bound of `ν`, `P(M_n ≥ x) ≥ ν {x} ^ (n + 1)`, and `I x ≥ -log ν {x}`
  (`MeasureTheory.Measure.neg_legendreRate_logMGF_le_log_measure`). If `ν {x} = 0`, both sides of
  the limit are `-∞`.

## Main results

* `MeasureTheory.Measure.hasLDP_sampleMeanLaw_real`: Cramér's theorem on `ℝ`.
* `MeasureTheory.Measure.tendsto_log_sampleMeanLaw_Ici`: the Cramér–Chernoff limit, for an
  integrable probability law and `x` at least its mean.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Theorem 2.2.3 and Corollary 2.2.19.
* O. Kallenberg, *Foundations of Modern Probability*, third edition, Springer, 2021,
  Theorem 24.3.
* R. Cerf and P. Petit, *A short proof of Cramér's theorem in ℝ*, Amer. Math. Monthly 118 (2011),
  arXiv:1002.3496, for the tail limit by the same cases at the essential supremum.
-/

public section

noncomputable section

open Filter Topology MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory.Measure

/-- **Cramér's theorem on the real line.** Let `ν` be a measure on `ℝ` of total mass at most `1`,
with no moment assumption. The measures `ν.sampleMeanLaw n`, for a probability law `ν` the laws of
the means of `n + 1` independent observations, satisfy the large deviation principle at the inverse
speed `(n + 1)⁻¹` with the rate `legendreRate ν.logMGF`. The rate is convex
(`TauCeti.Probability.convex_epigraph_legendreRate`) and need not be good. -/
theorem hasLDP_sampleMeanLaw_real (ν : Measure ℝ) (hν : ν univ ≤ 1) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) ν.sampleMeanLaw (legendreRate ν.logMGF) where
  lowerSemicontinuous := lowerSemicontinuous_legendreRate _
  lower_bound _ hG :=
    have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
    neg_biInf_legendreRate_le_liminf_sampleMeanLaw hG
  upper_bound F _ := limsup_coe_mul_log_sampleMeanLaw_le ν hν F

/-- **The Cramér–Chernoff limit.** For an integrable probability law `ν` on `ℝ` and `x` at least its
mean, the probabilities that the mean `M_n` of `n + 1` independent observations is at least `x`
satisfy `(n + 1)⁻¹ log P(M_n ≥ x) → -legendreRate ν.logMGF x`. -/
theorem tendsto_log_sampleMeanLaw_Ici (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {x : ℝ} (hx : ∫ y, y ∂ν ≤ x) :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) * ENNReal.log (ν.sampleMeanLaw n (Ici x)))
      atTop (𝓝 (-(legendreRate ν.logMGF x : EReal))) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_le_of_le (by isBoundedDefault)
    (.of_forall (log_sampleMeanLaw_Ici_le ν hν hx)))
  by_cases h : ∃ y > x, legendreRate ν.logMGF y ≠ ∞
  · -- The rate is finite beyond `x`: use the bound for the open half-line.
    obtain ⟨y, hxy, hy⟩ := h
    calc -(legendreRate ν.logMGF x : EReal)
        ≤ -((⨅ z ∈ Ioi x, legendreRate ν.logMGF z : ℝ≥0∞) : EReal) :=
          EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
            (biInf_Ioi_legendreRate_le hxy hy))
      _ ≤ _ := (hasLDP_sampleMeanLaw_real ν prob_le_one).lower_bound _ isOpen_Ioi
      _ ≤ _ := by
          simpa only [NNReal.coe_inv, NNReal.coe_natCast] using
            TauCeti.ENNReal.liminf_coe_mul_log_mono (l := atTop)
              (ε := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹)
              (.of_forall fun n ↦ measure_mono (μ := ν.sampleMeanLaw n) Ioi_subset_Ici_self)
  -- Otherwise there is no mass beyond `x`, by Chernoff's bound for one observation.
  push Not at h
  have hzero : ν (Ioi x) = 0 := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto x
    rw [← iUnion_Ici_eq_Ioi_of_lt_of_tendsto hu hlim, measure_iUnion_null_iff]
    intro k
    have hC := log_sampleMeanLaw_Ici_le ν hν (hx.trans (hu k).le) 0
    rw [h _ (hu k)] at hC
    simpa using hC
  refine le_liminf_of_le (by isBoundedDefault) (.of_forall fun n ↦ ?_)
  have hone : -(legendreRate ν.logMGF x : EReal) ≤ ENNReal.log (ν (Ici x)) := by
    have hae : ∀ᵐ y ∂ν, ⟪(1 : ℝ), y⟫ ≤ ⟪(1 : ℝ), x⟫ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with y hy
      simpa using hy
    simpa [Ici_def] using neg_legendreRate_logMGF_le_log_measure hae
  refine hone.trans ?_
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc ENNReal.log (ν (Ici x))
      = (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) * ENNReal.log (ν (Ici x) ^ (n + 1)) := by
        rw [ENNReal.log_pow, ← EReal.coe_coe_eq_natCast, EReal.coe_inv_mul_cancel_left hn]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (pow_measure_le_sampleMeanLaw_of_convex ν (convex_Ici x) n))
        (EReal.coe_nonneg.2 (by positivity))

end MeasureTheory.Measure
