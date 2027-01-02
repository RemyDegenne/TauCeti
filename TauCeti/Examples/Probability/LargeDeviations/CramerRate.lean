/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.LargeDeviations.LegendreRate
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Examples: closed forms of the Cramér rate

The Cramér rate `legendreRate ν.logMGF` of three laws `ν` on `ℝ`.

* **Bernoulli laws.** For a success probability `p` other than `0` and `1`, the rate at `x ∈ [0, 1]`
  is the binary relative entropy `x log (x / p) + (1 - x) log ((1 - x) / (1 - p))`
  (`TauCeti.Examples.Cramer.legendreRate_logMGF_bernoulliMeasure`). It is `∞` outside `[0, 1]`.
* **Poisson laws.** For a mean `θ ≠ 0`, the rate at `x ≥ 0` is `θ - x + x log (x / θ)`
  (`TauCeti.Examples.Cramer.legendreRate_logMGF_poissonMeasure`), which is `θ` at `x = 0`. It is `∞`
  at every `x < 0`.
* **Exponential laws.** For the rate parameter `r > 0`, the logarithmic moment generating function
  is `-log (1 - t / r)` for `t < r` and `⊤` for `t ≥ r`, and the Cramér rate at `x > 0` is
  `r x - 1 - log (r x)` (`TauCeti.Examples.Cramer.legendreRate_logMGF_expMeasure`). It is `∞` at
  every `x ≤ 0`. The law of mean `1` is the case `r = 1`.

At an interior point of the support the supremum `sup_t (t x - ν.logMGF t)` is attained. At the
boundary points `0` and `1` of the Bernoulli laws and `0` of the Poisson laws it is a limit as
`t → ±∞`, equal to `-log ν {x}`.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Exercise 2.2.23, p. 35.

## Provenance

The closed forms follow LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore
contributors: files `Bernoulli.lean`, `Poisson.lean` and `Exponential.lean` of
`LMLExplore/Probability/Distributions/ExponentialFamily/`, declarations
`LMLExplore.rateFunction_id_bernoulliMeasure`,
`LMLExplore.rateFunction_id_bernoulliMeasure_of_notMem`, `LMLExplore.expFamilyDiv_poissonMeasure`,
`LMLExplore.expFamilyRate_expMeasure` and `LMLExplore.expFamilyRate_expMeasure_of_nonpos`. They are
deduced there from the mean parametrization of exponential families. The proofs here are different:
they bound the supremum directly. The values of the Poisson rate at `x ≤ 0` are not in that source.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace unitInterval

namespace TauCeti.Examples.Cramer

/-- A real number that bounds every `t x - Λ t` and is at most the Legendre transform at `x` is its
value. -/
private theorem legendreRate_eq_ofReal {Λ : ℝ → EReal} {x b : ℝ}
    (hle : ∀ t, (⟪t, x⟫ : EReal) - Λ t ≤ b) (hge : (b : EReal) ≤ legendreRate Λ x) :
    legendreRate Λ x = ENNReal.ofReal b := by
  refine le_antisymm (legendreRate_le_iff.2 fun t ↦ (hle t).trans ?_)
    (EReal.coe_ennreal_le_coe_ennreal_iff.1 ?_)
  · rw [EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
  · rw [EReal.coe_ennreal_ofReal, EReal.coe_strictMono.monotone.map_max]
    exact max_le hge (EReal.coe_ennreal_nonneg _)

/-- The lower bound `-log ν {y | v x ≤ v y}` of the Cramér rate at a point `x` with `v y ≤ v x` for
`ν`-almost every `y`, as an inequality with a real logarithm. -/
private theorem neg_log_le_coe_legendreRate_logMGF {ν : Measure ℝ} [IsFiniteMeasure ν] {v x c : ℝ}
    (h : ∀ᵐ y ∂ν, ⟪v, y⟫ ≤ ⟪v, x⟫) (hc : 0 < c) (hν : ν.real {y | ⟪v, x⟫ ≤ ⟪v, y⟫} = c) :
    ((-Real.log c : ℝ) : EReal) ≤ legendreRate ν.logMGF x := by
  have hle := Measure.neg_legendreRate_logMGF_le_log_measure h
  rw [← ofReal_measureReal, hν, ENNReal.log_ofReal_of_pos hc] at hle
  rw [EReal.coe_neg]
  exact EReal.neg_le.1 hle

private theorem measurableSet_halfSpace (v x : ℝ) : MeasurableSet {y : ℝ | ⟪v, x⟫ ≤ ⟪v, y⟫} :=
  measurableSet_le (by fun_prop) (by fun_prop)

/-- **Young's inequality for `x log x`**: the convex conjugate of `s ↦ a exp s` is
`x ↦ x log (x / a) - x`. -/
private theorem mul_le_mul_log_div_add {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (s : ℝ) :
    x * s ≤ x * Real.log (x / a) + a * Real.exp s - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (mul_pos ha (Real.exp_pos s)).le
  have h := Real.add_one_le_exp (s - Real.log (x / a))
  rw [Real.exp_sub, Real.exp_log (div_pos hx ha), div_div_eq_mul_div, le_div_iff₀ hx] at h
  linarith

/-! ### Bernoulli laws -/

/-- The logarithmic moment generating function of the Bernoulli law with success probability `p` is
`log (1 - p + p exp t)`. -/
theorem logMGF_bernoulliMeasure (p : I) (t : ℝ) :
    Ber((1 : ℝ), 0, p).logMGF t = ((Real.log (1 - p + p * Real.exp t) : ℝ) : EReal) := by
  rw [Measure.logMGF_eq_cgf_id (integrable_bernoulliMeasure _ _ _ _), cgf_id_bernoulliMeasure]

private theorem ae_bernoulliMeasure {p : I} {P : ℝ → Prop} (hP : MeasurableSet {y | P y})
    (h1 : P 1) (h0 : P 0) : ∀ᵐ y ∂Ber((1 : ℝ), 0, p), P y :=
  ae_iff.2 (bernoulliMeasure_apply_of_notMem_of_notMem p hP.compl (by simpa) (by simpa))

/-- **Check: the Cramér rate of a Bernoulli law** with success probability `p ∉ {0, 1}` is the
binary relative entropy on `[0, 1]`, the end points included. -/
theorem legendreRate_logMGF_bernoulliMeasure {p : I} (hp0 : p ≠ 0) (hp1 : p ≠ 1) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    legendreRate Ber((1 : ℝ), 0, p).logMGF x =
      ENNReal.ofReal (x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))) := by
  have hp0' : (0 : ℝ) < p := unitInterval.pos_iff_ne_zero.2 hp0
  have hp1' : (0 : ℝ) < 1 - p := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hp1)
  refine legendreRate_eq_ofReal (fun t ↦ ?_) ?_
  · have hs : 0 < 1 - (p : ℝ) + p * Real.exp t := by positivity
    have h₁ := mul_le_mul_log_div_add hx.1 hp0' (t - Real.log (1 - p + p * Real.exp t))
    have h₂ := mul_le_mul_log_div_add (sub_nonneg.2 hx.2) hp1'
      (-Real.log (1 - p + p * Real.exp t))
    rw [Real.exp_sub, Real.exp_log hs] at h₁
    rw [Real.exp_neg, Real.exp_log hs] at h₂
    have hsum : (p : ℝ) * (Real.exp t / (1 - p + p * Real.exp t)) +
        (1 - p) * (1 - p + p * Real.exp t)⁻¹ = 1 := by
      field_simp
      ring
    rw [logMGF_bernoulliMeasure, ← EReal.coe_sub, EReal.coe_le_coe_iff, Real.inner_apply]
    linarith
  rcases hx.1.eq_or_lt with rfl | hx0
  · -- At `0` the rate is at least `-log ν {0} = -log (1 - p)`.
    have h := neg_log_le_coe_legendreRate_logMGF (v := -1) (x := 0)
      (ae_bernoulliMeasure (p := p) (by measurability) (by simp) (by simp)) hp1'
      (bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_halfSpace _ _) (by simp)
        (by simp))
    simpa using h
  rcases hx.2.eq_or_lt with rfl | hx1
  · -- At `1` the rate is at least `-log ν {1} = -log p`.
    have h := neg_log_le_coe_legendreRate_logMGF (v := 1) (x := 1)
      (ae_bernoulliMeasure (p := p) (by measurability) (by simp) (by simp)) hp0'
      (bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_halfSpace _ _) (by simp)
        (by simp))
    simpa using h
  -- In between, the supremum is attained at `t = log (x / p) - log ((1 - x) / (1 - p))`.
  have : 0 < 1 - x := sub_pos.2 hx1
  have h := sub_le_coe_legendreRate Ber((1 : ℝ), 0, p).logMGF
    (Real.log (x / p) - Real.log ((1 - x) / (1 - p))) x
  have hs : 1 - (p : ℝ) + p * Real.exp (Real.log (x / p) - Real.log ((1 - x) / (1 - p))) =
      ((1 - x) / (1 - p))⁻¹ := by
    rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
    field_simp
    ring
  rw [logMGF_bernoulliMeasure, hs, Real.log_inv, ← EReal.coe_sub, Real.inner_apply] at h
  refine le_trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_)) h
  ring

/-- **Check: the Cramér rate of a Bernoulli law is `∞` outside `[0, 1]`**, for every success
probability `p`. -/
theorem legendreRate_logMGF_bernoulliMeasure_of_notMem (p : I) {x : ℝ} (hx : x ∉ Icc 0 1) :
    legendreRate Ber((1 : ℝ), 0, p).logMGF x = ∞ := by
  rcases not_and_or.1 hx with hx | hx
  · have hx' : x < 0 := not_le.1 hx
    exact Measure.legendreRate_logMGF_eq_top_of_measure_eq_zero (v := -1)
      (bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_halfSpace _ _)
        (by simpa using hx'.trans one_pos) (by simpa using hx'))
  · have hx' : 1 < x := not_le.1 hx
    exact Measure.legendreRate_logMGF_eq_top_of_measure_eq_zero (v := 1)
      (bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_halfSpace _ _)
        (by simpa using hx') (by simpa using one_pos.trans hx'))

/-- At `p = 1 / 2` and `x = 1` the rate is `log 2`. -/
example : legendreRate Ber((1 : ℝ), 0, unitInterval.half).logMGF 1 =
    ENNReal.ofReal (Real.log 2) := by
  rw [legendreRate_logMGF_bernoulliMeasure (by simp [← unitInterval.coe_ne_zero])
    (by norm_num [← unitInterval.coe_ne_one]) (by simp)]
  simp

/-! ### Poisson laws -/

/-- The logarithmic moment generating function of the Poisson law of mean `θ` is
`θ (exp t - 1)`. -/
theorem logMGF_poissonMeasure (θ : ℝ≥0) (t : ℝ) :
    Po(ℝ, θ).logMGF t = ((θ * (Real.exp t - 1) : ℝ) : EReal) := by
  rw [Measure.logMGF_eq_cgf_id (integrable_exp_mul_id_map_cast_poissonMeasure θ t)]
  exact congrArg _ (congrFun (cgf_id_map_cast_poissonMeasure θ) t)

/-- **Check: the Cramér rate of a Poisson law** of mean `θ ≠ 0` at `x ≥ 0` is
`θ - x + x log (x / θ)`. At `x = 0` this is `θ`. -/
theorem legendreRate_logMGF_poissonMeasure {θ : ℝ≥0} (hθ : θ ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    legendreRate Po(ℝ, θ).logMGF x = ENNReal.ofReal (θ - x + x * Real.log (x / θ)) := by
  have hθ' : (0 : ℝ) < θ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hθ)
  refine legendreRate_eq_ofReal (fun t ↦ ?_) ?_
  · rw [logMGF_poissonMeasure, ← EReal.coe_sub, EReal.coe_le_coe_iff, Real.inner_apply]
    linarith [mul_le_mul_log_div_add hx hθ' t]
  rcases hx.eq_or_lt with rfl | hx
  · -- At `0` the rate is at least `-log ν {0} = θ`.
    have hset : Nat.cast ⁻¹' {y : ℝ | ⟪(-1 : ℝ), 0⟫ ≤ ⟪(-1 : ℝ), y⟫} = ({0} : Set ℕ) := by
      ext n
      simp
    have h := neg_log_le_coe_legendreRate_logMGF (ν := Po(ℝ, θ)) (v := -1) (x := 0)
      ((ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))).2
        (ae_of_all _ (by simp))) (Real.exp_pos (-θ)) (by
          rw [map_measureReal_apply (by fun_prop) (measurableSet_halfSpace _ _), hset,
            poissonMeasure_real_singleton_zero])
    simpa using h
  -- At `x > 0` the supremum is attained at `t = log (x / θ)`.
  have h := sub_le_coe_legendreRate Po(ℝ, θ).logMGF (Real.log (x / θ)) x
  rw [logMGF_poissonMeasure, Real.exp_log (div_pos hx hθ'), ← EReal.coe_sub, Real.inner_apply] at h
  refine le_trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_)) h
  field_simp
  ring

/-- **Check: the Cramér rate of a Poisson law is `∞` at every `x < 0`.** -/
theorem legendreRate_logMGF_poissonMeasure_of_neg (θ : ℝ≥0) {x : ℝ} (hx : x < 0) :
    legendreRate Po(ℝ, θ).logMGF x = ∞ := by
  refine Measure.legendreRate_logMGF_eq_top_of_measure_eq_zero (v := -1)
    (measure_eq_zero_iff_ae_notMem.2 ((ae_map_iff (by fun_prop)
      (measurableSet_halfSpace _ _).compl).2 (ae_of_all _ fun n ↦ ?_)))
  simpa using hx.trans_le n.cast_nonneg

/-- At `x = 0` the rate is the mean `θ`. -/
example {θ : ℝ≥0} (hθ : θ ≠ 0) : legendreRate Po(ℝ, θ).logMGF 0 = θ := by
  simp [legendreRate_logMGF_poissonMeasure hθ le_rfl]

/-- At `θ = 1` and `x = 2` the rate is `2 log 2 - 1`. -/
example : legendreRate Po(ℝ, 1).logMGF 2 = ENNReal.ofReal (2 * Real.log 2 - 1) := by
  rw [legendreRate_logMGF_poissonMeasure one_ne_zero zero_le_two]
  norm_num
  ring_nf

/-! ### Exponential laws -/

/-- The logarithmic moment generating function of the exponential law of rate `r > 0` is
`-log (1 - t / r)` at `t < r`. -/
theorem logMGF_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    (expMeasure r).logMGF t = ((-Real.log (1 - t / r) : ℝ) : EReal) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [Measure.logMGF_eq_cgf_id ((integrable_exp_mul_expMeasure_iff hr).2 ht),
    cgf_id_expMeasure hr ht, ← Real.log_inv, one_sub_div hr.ne', inv_div]

/-- The logarithmic moment generating function of the exponential law of rate `r > 0` is `⊤` at
`t ≥ r`. -/
theorem logMGF_expMeasure_of_le {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    (expMeasure r).logMGF t = ⊤ := by
  rw [Measure.logMGF_eq_top_iff]
  simpa only [Real.inner_apply, integrable_exp_mul_expMeasure_iff hr, not_lt] using ht

/-- **Check: the Cramér rate of an exponential law** of rate `r > 0` at `x > 0` is
`r x - 1 - log (r x)`. -/
theorem legendreRate_logMGF_expMeasure {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    legendreRate (expMeasure r).logMGF x = ENNReal.ofReal (r * x - 1 - Real.log (r * x)) := by
  have hrx : 0 < r * x := mul_pos hr hx
  refine legendreRate_eq_ofReal (fun t ↦ ?_) ?_
  · rcases le_or_gt r t with ht | ht
    · simp [logMGF_expMeasure_of_le hr ht]
    have ht' : 0 < 1 - t / r := sub_pos.2 ((div_lt_one hr).2 ht)
    have h := Real.log_le_sub_one_of_pos (mul_pos ht' hrx)
    rw [Real.log_mul ht'.ne' hrx.ne'] at h
    have hmul : (1 - t / r) * (r * x) = r * x - t * x := by field_simp
    rw [logMGF_expMeasure hr ht, ← EReal.coe_sub, EReal.coe_le_coe_iff, Real.inner_apply]
    linarith
  -- The supremum is attained at `t = r - 1 / x`.
  have h := sub_le_coe_legendreRate (expMeasure r).logMGF (r - 1 / x) x
  have hs : 1 - (r - 1 / x) / r = (r * x)⁻¹ := by
    field_simp
    ring
  rw [logMGF_expMeasure hr (sub_lt_self r (by positivity)), hs, Real.log_inv, ← EReal.coe_sub,
    Real.inner_apply] at h
  refine le_trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_)) h
  field_simp

/-- **Check: the Cramér rate of an exponential law is `∞` at every `x ≤ 0`.** For `r ≤ 0` this is a
statement on the zero measure. -/
theorem legendreRate_logMGF_expMeasure_of_nonpos (r : ℝ) {x : ℝ} (hx : x ≤ 0) :
    legendreRate (expMeasure r).logMGF x = ∞ := by
  have : IsFiniteMeasure (expMeasure r) := by
    rcases le_or_gt r 0 with hr | hr
    · rw [expMeasure_of_nonpos hr]
      infer_instance
    · have := isProbabilityMeasure_expMeasure hr
      infer_instance
  refine Measure.legendreRate_logMGF_eq_top_of_measure_eq_zero (v := -1)
    (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [ae_pos_expMeasure r] with y hy
  simpa using hx.trans_lt hy

/-- For the mean `1` the logarithmic moment generating function is `-log (1 - t)` at `t < 1`. -/
example {t : ℝ} (ht : t < 1) :
    (expMeasure 1).logMGF t = ((-Real.log (1 - t) : ℝ) : EReal) := by
  simpa using logMGF_expMeasure one_pos ht

/-- For the mean `1` the rate at `x = 2` is `1 - log 2`. -/
example : legendreRate (expMeasure 1).logMGF 2 = ENNReal.ofReal (1 - Real.log 2) := by
  rw [legendreRate_logMGF_expMeasure one_pos two_pos]
  norm_num

end TauCeti.Examples.Cramer
