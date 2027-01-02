/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter

/-!
# The Karamata representation of regularly varying functions

A measurable function `U` is regularly varying at `∞` with index `ρ` if and only if

`U x = c x * exp (∫ t in 1..x, ε t / t)` for `x > 0`,

for some measurable functions `c` and `ε` such that `c` has a positive limit at `∞`, and `ε` is
bounded and tends to `ρ` at `∞`. For `ρ = 0` this is the Karamata representation of slowly varying
functions.

## Main results

* `TauCeti.isRegularlyVarying_iff_exists_eq_mul_exp_integral`: the **Karamata representation
  theorem**. The functions `c` and `ε` can be chosen measurable, with `|ε t - ρ| ≤ 1` for all `t`.
* `TauCeti.isRegularlyVarying_mul_exp_integral`: the converse half under weaker hypotheses. The
  integral may start at any point `a`, and `c` need not be measurable; of `ε`, only the
  integrability of `ε t / t` between `a` and large points is needed, besides the limit `ρ`.
* `Measurable.exists_eq_add_integral_of_tendsto_add_sub`: the representation in additive form. If
  `f` is measurable and `f (y + u) - f y → ρ u` as `y → ∞` for every `u`, then
  `f y = d y + ∫ t in 0..y, e t`, where `d` has a finite limit at `∞` and `e` tends to `ρ`.

## Implementation notes

For the additive form, let `k y = f y - ρ y`, whose increments tend to `0`, and let
`e t = ρ + k (t + 1) - k t` for `t` larger than some `X ≥ 0`, and `e t = ρ` for the other `t`. For
`y ≥ X`, the difference `f y - ∫ t in 0..y, e t` is a constant plus the integral of `k y - k t` over
`t ∈ [y, y + 1]`, which tends to `0` by the uniform convergence theorem.

A regularly varying `U` is represented by applying the additive form to `f y = log (U (exp y))`.
The change of variables `s = log t` gives `ε t = e (log t)`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, Theorem 1.3.1.
* S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer, 2007,
  Corollary 2.1 (p. 29).

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/Analysis/Asymptotics/RegularVariation/Representation.lean`, declarations
`Asymptotics.IsRegularlyVarying.exists_eq_mul_exp_integral`,
`Asymptotics.isRegularlyVarying_of_eventually_eq_mul_exp_integral` and
`Asymptotics.eventually_exists_eq_add_integral_of_tendsto_add_sub`. Here the integrals start at `1`
and at `0` instead of at a large point, and the index is the limit of `ε` instead of the exponent of
a separate factor `x ^ ρ`.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {ρ : ℝ}

/-! ### Functions with the representation are regularly varying -/

/-- **Karamata representation**, converse half. If `c` has a positive limit at `∞`, `ε` tends to
`ρ`, and `ε t / t` is integrable on the intervals between `a` and large points, then
`x ↦ c x * exp (∫ t in a..x, ε t / t)` is regularly varying with index `ρ`. -/
theorem isRegularlyVarying_mul_exp_integral {c ε : ℝ → ℝ} {a c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : Tendsto c atTop (𝓝 c₀)) (hε : Tendsto ε atTop (𝓝 ρ))
    (hint : ∀ᶠ x in atTop, IntervalIntegrable (fun t ↦ ε t / t) volume a x) :
    IsRegularlyVarying ρ fun x ↦ c x * Real.exp (∫ t in a..x, ε t / t) := by
  obtain ⟨T, hT0, hT⟩ := ((eventually_gt_atTop 0).and (eventually_forall_ge_atTop.2 hint)).exists
  -- Cut off below `T`, the function `ε` is locally integrable.
  have hloc : LocallyIntegrable ((Ioi T).indicator ε) := locallyIntegrable_iff.2 fun K hK ↦ by
    obtain ⟨y, hyT, hKy⟩ := hK.bddAbove.exists_ge T
    have h : IntegrableOn (fun t ↦ t * (ε t / t)) (Ioc T y) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hyT).1
        (((hT T le_rfl).symm.trans (hT y hyT)).continuousOn_mul continuousOn_id)
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi]
    exact (h.congr_fun (fun t ht ↦ mul_div_cancel₀ _ (hT0.trans ht.1).ne')
      measurableSet_Ioc).mono_set fun t ht ↦ ⟨ht.1, hKy t ht.2⟩
  have hexp : IsRegularlyVarying ρ fun x ↦ Real.exp (∫ t in a..x, ε t / t) := by
    refine ⟨.of_forall fun x ↦ Real.exp_pos _, fun x hx ↦ ?_⟩
    -- The integral of `ε t / t` between `y` and `y * x` tends to `ρ * log x`.
    have hlim := Frullani.tendsto_integral_inv_smul_atTop (hloc.locallyIntegrableOn _) one_pos hx
      (hε.congr' <| (eventually_gt_atTop T).mono fun t ht ↦ (indicator_of_mem ht ε).symm)
    rw [div_one, smul_eq_mul] at hlim
    rw [Real.rpow_def_of_pos hx]
    refine hlim.rexp.congr' ?_
    have hyx : Tendsto (fun y ↦ y * x) atTop atTop := tendsto_id.atTop_mul_const hx
    filter_upwards [eventually_gt_atTop T, hyx.eventually_gt_atTop T] with y hy hyx
    rw [← Real.exp_sub, intervalIntegral.integral_interval_sub_left (hT _ hyx.le) (hT y hy.le),
      one_mul, mul_comm x]
    refine congrArg _ (intervalIntegral.integral_congr fun t ht ↦ ?_)
    have htT : t ∈ Ioi T := (lt_min hy hyx).trans_le ht.1
    simp only [indicator_of_mem htT, smul_eq_mul, div_eq_inv_mul]
  refine hexp.of_tendsto_div (hc.congr fun x ↦ ?_) hc₀
  rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-! ### Regularly varying functions have the representation -/

/-- If `k` is measurable, its increments `k (y + u) - k y` tend to `0` as `y → ∞` for every `u`, and
`k` is integrable on the bounded intervals of `[X, ∞)`, then the difference between `k y` and the
integral of `t ↦ k (t + 1) - k t` from `X` to `y` has a finite limit as `y → ∞`. -/
private theorem tendsto_sub_integral_add_one_sub {k : ℝ → ℝ} (hk : Measurable k)
    (hlim : ∀ u, Tendsto (fun y ↦ k (y + u) - k y) atTop (𝓝 0)) {X : ℝ}
    (hkint : ∀ a b, X ≤ a → X ≤ b → IntervalIntegrable k volume a b) :
    Tendsto (fun y ↦ k y - ∫ t in X..y, (k (t + 1) - k t)) atTop (𝓝 (∫ t in X..X + 1, k t)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [eventually_ge_atTop X, Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_add_sub_of_tendsto hk hlim 0 1) _ (half_pos hη)] with y hy hyu
  have hX1 : X ≤ X + 1 := by linarith
  have hy1 : X ≤ y + 1 := by linarith
  have hshift : ∫ t in X..y, (k (t + 1) - k t) = (∫ t in y..y + 1, k t) - ∫ t in X..X + 1, k t := by
    rw [intervalIntegral.integral_sub ((IntervalIntegrable.comp_add_right_iff).2
      (hkint _ _ hX1 hy1)) (hkint _ _ le_rfl hy), intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_interval_sub_interval_comm' (hkint _ _ hX1 hy1)
      (hkint _ _ le_rfl hy) (hkint _ _ hX1 le_rfl)]
  have hmean : k y - (∫ t in X..y, (k (t + 1) - k t)) - ∫ t in X..X + 1, k t =
      ∫ t in y..y + 1, (k y - k t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hkint _ _ hy hy1), hshift,
      intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
    ring
  rw [Real.dist_eq, hmean, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η / 2) fun t ht ↦ ?_).trans_lt
    (by simpa using hη)
  rw [uIoc_of_le (by linarith)] at ht
  have h := hyu (t - y) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [Pi.zero_apply, dist_zero_left, add_sub_cancel, norm_sub_rev] at h
  exact h.le

/-- **Karamata representation**, additive form. If `f` is measurable and
`f (y + u) - f y → ρ * u` as `y → ∞` for every `u`, then `f y = d y + ∫ t in 0..y, e t` for all
`y`, with measurable functions `d` and `e` such that `d` has a finite limit at `∞`, `e` tends to
`ρ`, and `|e t - ρ| ≤ 1` for all `t`. -/
theorem _root_.Measurable.exists_eq_add_integral_of_tendsto_add_sub {f : ℝ → ℝ}
    (hf : Measurable f) (hlim : ∀ u, Tendsto (fun y ↦ f (y + u) - f y) atTop (𝓝 (ρ * u))) :
    ∃ d e : ℝ → ℝ, Measurable d ∧ Measurable e ∧ (∃ C, Tendsto d atTop (𝓝 C)) ∧
      Tendsto e atTop (𝓝 ρ) ∧ (∀ t, |e t - ρ| ≤ 1) ∧ ∀ y, f y = d y + ∫ t in 0..y, e t := by
  let k : ℝ → ℝ := fun y ↦ f y - ρ * y
  have hk : Measurable k := by fun_prop
  have hklim (u : ℝ) : Tendsto (fun y ↦ k (y + u) - k y) atTop (𝓝 0) := by
    have h := (hlim u).sub_const (ρ * u)
    rw [sub_self] at h
    refine h.congr fun y ↦ ?_
    simp only [k]
    ring
  -- On some `[X, ∞)` with `X ≥ 0`, the oscillation of `k` is at most affine in the distance.
  obtain ⟨T, hT⟩ := hk.exists_abs_sub_le_of_tendsto_add_sub hklim one_half_pos one_half_pos
  let X := max T 0
  have hkint (a b : ℝ) (ha : X ≤ a) (hb : X ≤ b) : IntervalIntegrable k volume a b := by
    have hcont : Continuous fun t ↦ |k X| + (1 / 2 + 1 / 2 * |t - X|) := by fun_prop
    refine (hcont.intervalIntegrable a b).mono_fun' hk.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have htX : X ≤ t := (le_min ha hb).trans (uIoc_subset_uIcc ht).1
    have h := hT X t (le_max_left _ _) ((le_max_left _ _).trans htX)
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (k t) (k X)]
  let g : ℝ → ℝ := (Ioi X).indicator fun t ↦ k (t + 1) - k t
  have hg : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hg1 (t : ℝ) : |g t| ≤ 1 := by
    by_cases ht : t ∈ Ioi X
    · have htT : T ≤ t := (le_max_left _ _).trans (le_of_lt ht)
      have h := hT t (t + 1) htT (by linarith)
      simp only [g, indicator_of_mem ht]
      rw [add_sub_cancel_left, abs_one] at h
      linarith
    · simp [g, indicator_of_notMem ht]
  have hgint (a b : ℝ) : IntervalIntegrable g volume a b :=
    intervalIntegrable_const.mono_fun' hg.aestronglyMeasurable (.of_forall hg1)
  refine ⟨fun y ↦ k y - ∫ t in 0..y, g t, fun t ↦ ρ + g t,
    hk.sub (intervalIntegral.continuous_primitive hgint 0).measurable, hg.const_add ρ,
    ⟨∫ t in X..X + 1, k t, ?_⟩, ?_, fun t ↦ by simpa using hg1 t, fun y ↦ ?_⟩
  · refine (tendsto_sub_integral_add_one_sub hk hklim hkint).congr' ?_
    filter_upwards [eventually_ge_atTop X] with y hy
    rw [intervalIntegral.integral_of_le hy,
      intervalIntegral.integral_of_le ((le_max_right T 0).trans hy),
      setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right (le_max_right T 0)]
  · have h := (hklim 1).const_add ρ
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop X] with t ht
    simp only [g, indicator_of_mem (mem_Ioi.2 ht)]
  · rw [intervalIntegral.integral_add intervalIntegrable_const (hgint 0 y),
      intervalIntegral.integral_const]
    simp only [k, smul_eq_mul, sub_zero]
    ring

/-- **Karamata representation theorem.** A measurable function `U` is regularly varying with index
`ρ` if and only if `U x = c x * exp (∫ t in 1..x, ε t / t)` for all `x > 0`, with measurable
functions `c` and `ε` such that `c` has a positive limit at `∞`, `ε` tends to `ρ`, and
`|ε t - ρ| ≤ 1` for all `t`. The case `ρ = 0` is the representation of slowly varying functions. -/
theorem isRegularlyVarying_iff_exists_eq_mul_exp_integral {U : ℝ → ℝ} (hU : Measurable U) :
    IsRegularlyVarying ρ U ↔ ∃ c ε : ℝ → ℝ, Measurable c ∧ Measurable ε ∧
      (∃ c₀ > 0, Tendsto c atTop (𝓝 c₀)) ∧ Tendsto ε atTop (𝓝 ρ) ∧ (∀ t, |ε t - ρ| ≤ 1) ∧
      ∀ x > 0, U x = c x * Real.exp (∫ t in 1..x, ε t / t) := by
  refine ⟨fun h ↦ ?_, fun ⟨c, ε, _, hε, ⟨c₀, hc₀, hcl⟩, hεl, hε1, hUc⟩ ↦ ?_⟩
  · obtain ⟨d, e, hd, he, ⟨C, hC⟩, hel, he1, hfe⟩ :=
      (hU.comp Real.measurable_exp).log.exists_eq_add_integral_of_tendsto_add_sub (ρ := ρ)
        fun u ↦ by
          have hu := (h.tendsto_log_exp_add_sub u).add_const (ρ * u)
          rw [zero_add] at hu
          refine hu.congr fun y ↦ ?_
          simp only [Function.comp_apply]
          ring
    refine ⟨fun x ↦ U x * Real.exp (d (Real.log x) - Real.log (U x)), fun t ↦ e (Real.log t),
      hU.mul ((hd.comp Real.measurable_log).sub hU.log).exp, he.comp Real.measurable_log,
      ⟨Real.exp C, Real.exp_pos C, ?_⟩, hel.comp Real.tendsto_log_atTop, fun t ↦ he1 _,
      fun x hx ↦ ?_⟩
    · refine (hC.comp Real.tendsto_log_atTop).rexp.congr' ?_
      filter_upwards [h.eventually_pos] with x hx
      rw [Real.exp_sub, Real.exp_log hx, mul_div_cancel₀ _ hx.ne', Function.comp_apply]
    · -- The change of variables `s = log t`.
      have hpos {t : ℝ} (ht : t ∈ uIcc 1 x) : 0 < t := (lt_min one_pos hx).trans_le ht.1
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := e)
        (Real.continuousOn_log.mono fun t ht ↦ (hpos ht).ne')
        (fun t ht ↦ Real.hasDerivAt_log (hpos (Ioo_subset_Icc_self ht)).ne')
        (fun t ht ↦ (inv_pos.2 (hpos (Ioo_subset_Icc_self ht))).le)
      have hfx := hfe (Real.log x)
      simp only [Function.comp_apply, Real.log_one, ← div_eq_mul_inv, Real.exp_log hx] at hsub hfx
      rw [hsub, mul_assoc, ← Real.exp_add, hfx, sub_add_cancel_left, neg_add_cancel, Real.exp_zero,
        mul_one]
  · have hint : ∀ᶠ x in atTop, IntervalIntegrable (fun t ↦ ε t / t) volume 1 x := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hinv : IntervalIntegrable (fun t ↦ t⁻¹) volume 1 x :=
        intervalIntegrable_inv_iff.2 (.inr (notMem_uIcc_of_lt one_pos hx))
      refine (hinv.norm.const_mul (|ρ| + 1)).mono_fun' (hε.div measurable_id).aestronglyMeasurable
        (.of_forall fun t ↦ ?_)
      simp only [div_eq_mul_inv, norm_mul]
      gcongr
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (ε t) ρ, hε1 t]
    refine (isRegularlyVarying_mul_exp_integral hc₀ hcl hεl hint).congr ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using (hUc x hx).symm

end TauCeti
