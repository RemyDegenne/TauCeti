/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Laplace.Continuity
import TauCeti.Analysis.CompletelyMonotone.Laplace.Convolution
import TauCeti.Analysis.CompletelyMonotone.Power

/-!
# Karamata's Tauberian theorem

Let `μ` be a measure on `ℝ≥0` whose exponential kernel is integrable at every positive parameter,
`∫ e^{-tp} dμ < ∞` for all `t > 0`, and let `U x = μ [0, x]` be its mass function. Karamata's
theorem says that the growth of `U` at `∞` and the growth of the Laplace transform of `μ` at `0`
determine each other on the scale of regularly varying functions: for `G` regularly varying with
index `ρ > -1`,
`∫ e^{-p/x} dμ / G x → c` if and only if `U x / G x → c / Γ(1 + ρ)`, as `x → ∞`. The measure may
have infinite mass, as renewal measures do, and `G` need not be measurable.

The form at the origin exchanges `0` and `∞`: the behaviour of `U` at `0` and that of the transform
at `∞` determine each other. For `G` measurable and regularly varying at `∞` with index `-ρ`, where
`ρ > -1`, `∫ e^{-sp} dμ / G s → c` if and only if `U (1/s) / G s → c / Γ(1 + ρ)`, as `s → ∞`. Here
the exponential kernel needs to be integrable at one parameter only.

The *Abelian* halves pass from the mass function to the transform. By integration by parts
`∫ e^{-p/x} dμ = ∫_0^∞ U(x v) e^{-v} dv`, and `U(x v)`, divided by the comparison function at the
scale `x`, converges to a multiple of `v ^ ρ`. At `∞` it is dominated by a power of `v`, uniformly
in large `x`, and no integrability hypothesis on `μ` is needed. At the origin, where `x ↓ 0`, it is
dominated by a power of `v` times `e^{v/2}`: Potter's bounds, which use measurability of `G`,
compare the values of `G`, and the integrability of the kernel bounds `U(x v)` when `x v` is not
small. The *Tauberian* halves pass from the transform to the mass function. The dilated measures
`μ (x ·)`, divided by the comparison function, have transforms converging to `c t ^ (-ρ)`, the
transform of the measure with mass function `c x ^ ρ / Γ(1 + ρ)`, and the continuity theorem for
Laplace transforms gives convergence of the mass functions.

## Main results

* `TauCeti.RepresentsLaplaceOnIoi.massFunction_eq_rpow_div_Gamma`: the measure with Laplace
  transform `t ^ (-ρ)` has mass function `x ^ ρ / Γ(1 + ρ)` on `[0, ∞)`.
* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div`: the Abelian half, for an arbitrary
  measure `μ`.
* `TauCeti.IsRegularlyVarying.tendsto_massFunction_div`: the Tauberian half, for `μ` with
  exponential kernel integrable at every positive parameter.
* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div_iff`: Karamata's theorem for a
  regularly varying comparison function `G`, under the same hypothesis on `μ`.
* `TauCeti.tendsto_laplaceTransform_div_iff`: Karamata's theorem for `s ^ (-ρ) * L (1 / s)` as
  `s ↓ 0`, where `L` is slowly varying, under the same hypothesis on `μ`.
* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div_massFunction`: if `U` is regularly
  varying with index `ρ`, then `∫ e^{-p/x} dμ / U x → Γ(1 + ρ)`.
* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_div_atTop`,
  `TauCeti.IsRegularlyVarying.tendsto_massFunction_inv_div`: the Abelian and the Tauberian half at
  the origin, for `μ` with exponential kernel integrable at some parameter. Only the Abelian half
  needs `G` to be measurable.
* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_div_atTop_iff`: Karamata's theorem at the
  origin for a measurable regularly varying comparison function `G`, under the same hypothesis on
  `μ`.
* `TauCeti.tendsto_laplaceTransform_div_atTop_iff`: Karamata's theorem at the origin for
  `s ^ (-ρ) * L s` as `s → ∞`, where `L` is measurable and slowly varying, under the same hypothesis
  on `μ`.

## References

* J. Korevaar, *Tauberian Theory: A Century of Developments*, Grundlehren der mathematischen
  Wissenschaften 329, Springer, 2004, Theorem IV.8.1, p. 193; for the form at the origin,
  Theorem I.15.3, p. 30 (the Tauberian half, with constant `L` and `ρ > 0`), and Remarks I.15.4,
  p. 32 (slowly varying `L`).
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, Theorems 1.7.1 and 1.7.1'.
* J. Karamata, *Über die Hardy–Littlewoodschen Umkehrungen des Abelschen Stetigkeitssatzes*,
  Math. Z. 32 (1930), 319–320.

## Provenance

The form at the origin is adapted from LMLExplore
(https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0: file
`LMLExplore/Analysis/Asymptotics/RegularVariation/Tauberian.lean`, Copyright (c) 2027 LMLExplore
contributors, declaration `MeasureTheory.tendsto_measureReal_Ioc_div_nhdsGT_zero_iff`, and file
`LMLExplore/Analysis/Asymptotics/RegularVariation/Abelian.lean`, Copyright (c) 2026 LMLExplore
contributors, declarations `MeasureTheory.tendsto_setIntegral_exp_neg_mul_div_atTop` and
`Asymptotics.IsRegularlyVarying.exists_eventually_comp_mul_div_le_nhdsGT_zero`. Here the measure is
on `ℝ≥0` and its mass at `0` is counted, the comparison function varies regularly at `∞` instead of
at `0`, and the proof of the Tauberian half is the one used at `∞`.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### The measure with Laplace transform `t ^ (-ρ)` -/

/-- The mass function of a measure representing `t ^ (-ρ)` is homogeneous of degree `ρ`. -/
private theorem massFunction_eq_rpow_mul {ν : Measure ℝ≥0} {ρ : ℝ}
    (hν : RepresentsLaplaceOnIoi ν fun t ↦ t ^ (-ρ)) {x : ℝ} (hx : 0 < x) :
    massFunction ν x = x ^ ρ * massFunction ν 1 := by
  lift x to ℝ≥0 using hx.le
  have hx' : 0 < x := by exact_mod_cast hx
  -- Dilating `ν` by `x` and scaling it by `x ^ (-ρ)` both represent `t ↦ (x t) ^ (-ρ)`.
  have h₂ := (hν.smul (x ^ (-ρ))).congr (g := fun t ↦ ((x : ℝ) * t) ^ (-ρ)) fun t ht ↦ by
    simp only [mul_rpow x.coe_nonneg (mem_Ioi.mp ht).le, NNReal.coe_rpow]
  have h := congrArg (massFunction · (x : ℝ)) ((hν.comp_const_mul hx').unique h₂)
  simp only [massFunction_map_const_mul _ hx'.ne', div_self hx.ne', massFunction_smul_measure,
    ENNReal.coe_toReal, NNReal.coe_rpow] at h
  rw [h, ← mul_assoc, ← rpow_add hx, add_neg_cancel, rpow_zero, one_mul]

/-- **The measure with Laplace transform `t ^ (-ρ)`.** Its mass function is
`x ^ ρ / Γ(1 + ρ)` on `[0, ∞)`; at `x = 0` this is the mass of the origin, `1` if `ρ = 0` and `0`
otherwise. No condition on `ρ` is imposed, since `t ^ (-ρ)` is a Laplace transform only for
`ρ ≥ 0`. -/
theorem RepresentsLaplaceOnIoi.massFunction_eq_rpow_div_Gamma {ν : Measure ℝ≥0} {ρ : ℝ}
    (hν : RepresentsLaplaceOnIoi ν fun t ↦ t ^ (-ρ)) {x : ℝ} (hx : 0 ≤ x) :
    massFunction ν x = x ^ ρ / Gamma (1 + ρ) := by
  have := Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    (by fun_prop) (fun p : ℝ≥0 ↦ exp_pos (-(1 * (p : ℝ)))) (hν.integrable one_pos)
  have hρ : 0 ≤ ρ := by
    have h := laplaceTransform_anti (hν.integrable one_pos) one_le_two
    rw [← hν.eq_laplaceTransform one_pos, ← hν.eq_laplaceTransform two_pos, one_rpow] at h
    by_contra! hneg
    exact (one_lt_rpow one_lt_two (neg_pos.mpr hneg)).not_ge h
  have h := laplaceTransform_inv_eq_integral_massFunction_mul ν one_pos
  rw [← hν.eq_laplaceTransform (inv_pos.mpr one_pos), inv_one, one_rpow,
    setIntegral_congr_fun (g := fun v ↦ massFunction ν 1 * (exp (-v) * v ^ (1 + ρ - 1)))
      measurableSet_Ioi fun v hv ↦ by
        dsimp only
        rw [one_mul, massFunction_eq_rpow_mul hν hv, add_sub_cancel_left]
        ring,
    integral_const_mul, ← Gamma_eq_integral (by linarith)] at h
  have hpos (y : ℝ) (hy : 0 < y) : massFunction ν y = y ^ ρ / Gamma (1 + ρ) := by
    rw [massFunction_eq_rpow_mul hν hy, div_eq_mul_inv, eq_inv_of_mul_eq_one_left h.symm]
  rcases hx.eq_or_lt with rfl | hx
  · -- At the origin, both sides are continuous from the right.
    have hU := (continuousWithinAt_massFunction ν 0).mono Ioi_subset_Ici_self
    have hP : ContinuousWithinAt (fun y : ℝ ↦ y ^ ρ / Gamma (1 + ρ)) (Ioi 0) 0 :=
      ((continuous_rpow_const hρ).div_const _).continuousWithinAt
    exact tendsto_nhds_unique (hU.tendsto.congr' (eventually_mem_nhdsWithin.mono hpos)) hP
  · exact hpos x hx

/-- The measure with Laplace transform `t ^ (-ρ)` has no atoms in `(0, ∞)`. -/
private theorem RepresentsLaplaceOnIoi.measure_setOf_coe_eq_zero {ν : Measure ℝ≥0} {ρ : ℝ}
    (hν : RepresentsLaplaceOnIoi ν fun t ↦ t ^ (-ρ)) {x : ℝ} (hx : 0 < x) :
    ν {p : ℝ≥0 | (p : ℝ) = x} = 0 := by
  have := Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    (by fun_prop) (fun p : ℝ≥0 ↦ exp_pos (-(1 * (p : ℝ)))) (hν.integrable one_pos)
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ρ / Gamma (1 + ρ)) x :=
    (continuousAt_id.rpow_const (.inl hx.ne')).div_const _
  refine (continuousAt_massFunction_iff ν x).mp (hcont.congr ?_)
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (hν.massFunction_eq_rpow_div_Gamma hy.le).symm

/-! ### The two halves along a filter of scales

The theorems at `∞` and at the origin have the same proof, along the filters `atTop` and `𝓝[>] 0`
of scales `x`. -/

variable {μ : Measure ℝ≥0} {ρ c : ℝ} {G : ℝ → ℝ}

/-- Integrability of the majorants in the Abelian halves. -/
private theorem integrableOn_mul_one_add_rpow_mul_exp_neg_mul (M : ℝ) {σ b : ℝ} (hσ : -1 < σ)
    (hb : 0 < b) :
    IntegrableOn (fun v : ℝ ↦ M * (1 + (2 * v) ^ σ) * exp (-(b * v))) (Ioi 0) := by
  have h (s : ℝ) (hs : -1 < s) : IntegrableOn (fun v : ℝ ↦ v ^ s * exp (-(b * v))) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hb
  refine IntegrableOn.congr_fun
    (((h 0 neg_one_lt_zero).add ((h σ hσ).const_mul (2 ^ σ))).const_mul M)
    (fun v hv ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, rpow_zero, mul_rpow zero_le_two (mem_Ioi.mp hv).le]
  ring

/-- If a nondecreasing function is asymptotic to a positive multiple of `G` along a filter `l` of
positive scales, then the index of `G` is nonnegative. -/
private theorem nonneg_of_tendsto_div {l : Filter ℝ} [l.NeBot] {f : ℝ → ℝ}
    (hl : ∀ᶠ x in l, 0 < x ∧ 0 < G x) (hmul : ∀ v > 0, Tendsto (fun x ↦ x * v) l l)
    (hG : ∀ v > 0, Tendsto (fun x ↦ G (x * v) / G x) l (𝓝 (v ^ ρ)))
    (hf : ∀ᶠ x in l, f x ≤ f (x * 2)) (h : Tendsto (fun x ↦ f x / G x) l (𝓝 c)) (hc : 0 < c) :
    0 ≤ ρ := by
  have hlim := (h.comp (hmul 2 two_pos)).mul (hG 2 two_pos)
  have hle : c ≤ c * 2 ^ ρ := by
    refine le_of_tendsto_of_tendsto h hlim ?_
    filter_upwards [hl, (hmul 2 two_pos).eventually hl, hf] with x hx hx2 hfx
    rw [Function.comp_apply, div_mul_div_cancel₀ hx2.2.ne']
    exact div_le_div_of_nonneg_right hfx hx.2.le
  by_contra! hρ
  exact (mul_lt_of_lt_one_right hc (rpow_lt_one_of_one_lt_of_neg one_lt_two hρ)).not_ge hle

/-- The Abelian half along a filter `l` of positive scales, by dominated convergence. -/
private theorem tendsto_laplaceTransform_inv_div_of_le {l : Filter ℝ} [l.NeBot]
    [l.IsCountablyGenerated] [IsLocallyFiniteMeasure μ] (hl : ∀ᶠ x in l, 0 < x ∧ 0 < G x)
    (hmul : ∀ v > 0, Tendsto (fun x ↦ x * v) l l)
    (hG : ∀ v > 0, Tendsto (fun x ↦ G (x * v) / G x) l (𝓝 (v ^ ρ)))
    {B : ℝ → ℝ} (hB : IntegrableOn B (Ioi 0))
    (hdom : ∀ᶠ x in l, ∀ v > 0, massFunction μ (x * v) / G x * exp (-v) ≤ B v)
    (h : Tendsto (fun x ↦ massFunction μ x / G x) l (𝓝 c)) :
    Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) l (𝓝 (c * Gamma (1 + ρ))) := by
  have hmeas (x : ℝ) : AEStronglyMeasurable
      (fun v ↦ massFunction μ (x * v) / G x * exp (-v)) (volume.restrict (Ioi 0)) := by
    fun_prop
  have hle : ∀ᶠ x in l, ∀ v > (0 : ℝ), ‖massFunction μ (x * v) / G x * exp (-v)‖ ≤ B v := by
    filter_upwards [hdom, hl] with x hx hGx v hv
    rw [norm_of_nonneg
      (mul_nonneg (div_nonneg (massFunction_nonneg _ _) hGx.2.le) (exp_pos _).le)]
    exact hx v hv
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (F := fun x v ↦ massFunction μ (x * v) / G x * exp (-v))
    (f := fun v ↦ c * (exp (-v) * v ^ (1 + ρ - 1))) B (.of_forall hmeas)
    (hle.mono fun x hx ↦ (ae_restrict_mem measurableSet_Ioi).mono hx) hB
    ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ ?_)
  · have hint : ∫ v in Ioi (0 : ℝ), c * (exp (-v) * v ^ (1 + ρ - 1)) = c * Gamma (1 + ρ) := by
      have hc : 0 ≤ c := ge_of_tendsto h <| hl.mono fun x hx ↦
        div_nonneg (massFunction_nonneg μ x) hx.2.le
      rcases hc.eq_or_lt' with rfl | hc
      · simp
      -- If `c > 0`, then `ρ ≥ 0`, since the mass function is nondecreasing.
      have hρ := nonneg_of_tendsto_div hl hmul hG (hl.mono fun x hx ↦
        monotone_massFunction μ (le_mul_of_one_le_right hx.1.le one_le_two)) h hc
      rw [integral_const_mul, ← Gamma_eq_integral (by linarith)]
    rw [hint] at hlim
    refine hlim.congr' ?_
    filter_upwards [hl] with x hx
    rw [laplaceTransform_inv_eq_integral_massFunction_mul μ hx.1, ← integral_div]
    congr 1 with v
    ring
  · have hlim := ((h.comp (hmul v hv)).mul (hG v hv)).mul_const (exp (-v))
    rw [mul_assoc, mul_comm (v ^ ρ), ← add_sub_cancel_left 1 ρ] at hlim
    refine hlim.congr' ?_
    filter_upwards [(hmul v hv).eventually hl] with x hx
    rw [Function.comp_apply, div_mul_div_cancel₀ hx.2.ne']

/-- The Tauberian half along a filter `l` of positive scales, given the measure `ν` with Laplace
transform `t ^ (-ρ)`. The dilated measures `μ (x ·) / G x` converge to `c ν` by the continuity
theorem. -/
private theorem tendsto_massFunction_div_of_representsLaplaceOnIoi {l : Filter ℝ}
    [l.IsCountablyGenerated] (hl : ∀ᶠ x in l, 0 < x ∧ 0 < G x)
    (hmul : ∀ v > 0, Tendsto (fun x ↦ x * v) l l)
    (hG : ∀ v > 0, Tendsto (fun x ↦ G (x * v) / G x) l (𝓝 (v ^ ρ)))
    (hμ : ∀ᶠ x in l, Integrable (fun p : ℝ≥0 ↦ exp (-(x⁻¹ * p))) μ) (hc : 0 ≤ c)
    {ν : Measure ℝ≥0} (hν : RepresentsLaplaceOnIoi ν fun t ↦ t ^ (-ρ))
    (h : Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) l (𝓝 c)) :
    Tendsto (fun x ↦ massFunction μ x / G x) l (𝓝 (c / Gamma (1 + ρ))) := by
  lift c to ℝ≥0 using hc
  have hatom : ((c : ℝ≥0∞) • ν) {p : ℝ≥0 | (p : ℝ) = 1} = 0 := by
    rw [smul_apply, hν.measure_setOf_coe_eq_zero one_pos, smul_zero]
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  -- Replace the sequence by one with values in `(0, ∞)`.
  obtain ⟨y, hy, huy⟩ : ∃ y : ℕ → ℝ≥0, (∀ k, 0 < y k) ∧ ∀ᶠ k in atTop, (y k : ℝ) = u k := by
    refine ⟨fun k ↦ if 0 < (u k).toNNReal then (u k).toNNReal else 1, fun k ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hk
      exacts [hk, one_pos]
    · filter_upwards [hu.eventually hl] with k hk
      rw [ite_eq_left (toNNReal_pos.2 hk.1), coe_toNNReal _ hk.1.le]
  have hy_lim : Tendsto (fun k ↦ (y k : ℝ)) atTop l := hu.congr' (huy.mono fun _ ↦ Eq.symm)
  have hGy := hy_lim.eventually hl
  have key := (hν.smul c).tendsto_massFunction (v := 1) (t₀ := 1)
    (μ := fun k ↦ ENNReal.ofReal (G (y k))⁻¹ • μ.map ((y k)⁻¹ * ·)) ?_ (fun t ht ↦ ?_) hatom
  · rw [massFunction_smul_measure, ENNReal.coe_toReal,
      hν.massFunction_eq_rpow_div_Gamma zero_le_one, one_rpow, mul_one_div] at key
    refine key.congr' ?_
    filter_upwards [huy, hGy] with k hk hGk
    rw [massFunction_smul_measure, massFunction_map_const_mul _ (inv_ne_zero (hy k).ne'),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hGk.2.le), NNReal.coe_inv, one_div, inv_inv, hk,
      inv_mul_eq_div, Function.comp_apply]
  · filter_upwards [hy_lim.eventually hμ] with k hk
    refine (integrable_exp_neg_mul_map_const_mul_iff.mpr ?_).smul_measure ENNReal.ofReal_ne_top
    simpa only [mul_one, NNReal.coe_inv] using hk
  · -- The transform at `t` is `∫ e^{-p/(x/t)} dμ / G (x/t)` times `G (x/t) / G x`.
    have hyt : Tendsto (fun k ↦ (y k : ℝ) * t⁻¹) atTop l := (hmul _ (inv_pos.mpr ht)).comp hy_lim
    have hlim := (h.comp hyt).mul ((hG t⁻¹ (inv_pos.mpr ht)).comp hy_lim)
    rw [inv_rpow ht.le, ← rpow_neg ht.le] at hlim
    refine hlim.congr' ?_
    filter_upwards [hGy, hyt.eventually hl] with k hGk hGkt
    rw [laplaceTransform_smul_measure, laplaceTransform_map_const_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hGk.2.le), NNReal.coe_inv, inv_mul_eq_div]
    simp only [Function.comp_apply, mul_inv, inv_inv]
    rw [div_mul_div_cancel₀ hGkt.2.ne']

/-- The Tauberian half along a filter `l` of positive scales. -/
private theorem tendsto_massFunction_div_of_tendsto {l : Filter ℝ} [l.NeBot]
    [l.IsCountablyGenerated] (hl : ∀ᶠ x in l, 0 < x ∧ 0 < G x)
    (hmul : ∀ v > 0, Tendsto (fun x ↦ x * v) l l)
    (hG : ∀ v > 0, Tendsto (fun x ↦ G (x * v) / G x) l (𝓝 (v ^ ρ)))
    (hμ : ∀ᶠ x in l, Integrable (fun p : ℝ≥0 ↦ exp (-(x⁻¹ * p))) μ)
    (h : Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) l (𝓝 c)) :
    Tendsto (fun x ↦ massFunction μ x / G x) l (𝓝 (c / Gamma (1 + ρ))) := by
  have hc : 0 ≤ c := ge_of_tendsto h <| hl.mono fun x hx ↦
    div_nonneg (laplaceTransform_nonneg μ _) hx.2.le
  rcases hc.eq_or_lt' with rfl | hc
  · -- If `c = 0`, use `U x ≤ e ∫ e^{-p/x} dμ`.
    have hlim := h.const_mul (exp 1)
    rw [mul_zero] at hlim
    rw [zero_div]
    refine squeeze_zero' ?_ ?_ hlim
    · exact hl.mono fun x hx ↦ div_nonneg (massFunction_nonneg μ x) hx.2.le
    · filter_upwards [hl, hμ] with x hx hμx
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (massFunction_le_exp_one_mul_laplaceTransform_inv hμx) hx.2.le
  -- If `c > 0`, then `ρ ≥ 0`, since the transform is nondecreasing in the scale.
  have hρ := nonneg_of_tendsto_div hl hmul hG (((hmul 2 two_pos).eventually hμ).mp <|
    hl.mono fun x hx hμx ↦ laplaceTransform_anti hμx
      (inv_anti₀ hx.1 (le_mul_of_one_le_right hx.1.le one_le_two))) h hc
  obtain ⟨ν, hν⟩ := exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi
    (isCompletelyMonotoneOnIoi_rpow_neg hρ)
  exact tendsto_massFunction_div_of_representsLaplaceOnIoi hl hmul hG hμ hc.le hν h

/-! ### Karamata's theorem at infinity -/

/-- **Karamata's theorem, Abelian half.** Let `G` be regularly varying with index `ρ`. If the mass
function `U` of a measure `μ` on `ℝ≥0` satisfies `U x / G x → c` as `x → ∞`, then
`∫ e^{-p/x} dμ / G x → c Γ(1 + ρ)`. Neither integrability of the kernel nor local finiteness of `μ`
is assumed. For `ρ < 0` the hypothesis forces `c = 0`, as `U` is nondecreasing. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_inv_div (hG : IsRegularlyVarying ρ G)
    (h : Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 (c * Gamma (1 + ρ))) := by
  have hc : 0 ≤ c :=
    ge_of_tendsto h <| hG.eventually_pos.mono fun x hx ↦ div_nonneg (massFunction_nonneg μ x) hx.le
  by_cases hloc : IsLocallyFiniteMeasure μ
  · have hmono := (monotone_massFunction μ).monotoneOn (Ici 0)
    have hσ : 0 ≤ |ρ| + 1 := by positivity
    have hUG : ∀ᶠ x in atTop, massFunction μ x ≤ (c + 1) * G x := by
      filter_upwards [hG.eventually_pos, h.eventually_le_const (lt_add_one c)] with x hx hxc
      exact (div_le_iff₀ hx).1 hxc
    refine tendsto_laplaceTransform_inv_div_of_le ((eventually_gt_atTop 0).and hG.eventually_pos)
      (fun v hv ↦ tendsto_id.atTop_mul_const hv) hG.tendsto_div
      (integrableOn_mul_one_add_rpow_mul_exp_neg_mul (c + 1) (neg_one_lt_zero.trans_le hσ) one_pos)
      ?_ h
    filter_upwards [hG.eventually_comp_mul_le hmono (by linarith) hUG hσ
      ((le_abs_self ρ).trans_lt (lt_add_one _)), hG.eventually_pos] with x hx hGx v hv
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hGx).2 (hx v hv.le)) (exp_pos _).le
  · -- Otherwise `U` vanishes near `∞` and the kernel is integrable at no parameter.
    have hU : ∀ᶠ x in atTop, massFunction μ x = 0 := by
      simpa using mt isLocallyFiniteMeasure_of_frequently_massFunction_ne_zero hloc
    have hL (t : ℝ) : laplaceTransform μ t = 0 := by
      rw [laplaceTransform_apply, integral_undef]
      exact fun hi ↦ hloc <| Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
        (by fun_prop) (fun p : ℝ≥0 ↦ exp_pos (-(t * (p : ℝ)))) hi
    have hc : c = 0 := tendsto_nhds_unique h <|
      tendsto_const_nhds.congr' (hU.mono fun x hx ↦ by simp [hx])
    simp [hL, hc]

/-- **Karamata's theorem, Tauberian half.** Let `μ` be a measure on `ℝ≥0` whose exponential kernel
is integrable at every positive parameter, and let `G` be regularly varying with index `ρ`. If
`∫ e^{-p/x} dμ / G x → c` as `x → ∞`, then the mass function `U` of `μ` satisfies
`U x / G x → c / Γ(1 + ρ)`. -/
theorem IsRegularlyVarying.tendsto_massFunction_div (hG : IsRegularlyVarying ρ G)
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) μ)
    (h : Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 (c / Gamma (1 + ρ))) :=
  tendsto_massFunction_div_of_tendsto ((eventually_gt_atTop 0).and hG.eventually_pos)
    (fun _ hv ↦ tendsto_id.atTop_mul_const hv) hG.tendsto_div
    ((eventually_gt_atTop 0).mono fun _ hx ↦ hμ _ (inv_pos.mpr hx)) h

/-- **Karamata's Tauberian theorem.** Let `μ` be a measure on `ℝ≥0` whose exponential kernel is
integrable at every positive parameter, with mass function `U`, and let `G` be regularly varying
with index `ρ > -1`. Then, for every real `c`, `∫ e^{-p/x} dμ / G x → c` if and only if
`U x / G x → c / Γ(1 + ρ)`, as `x → ∞`. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_inv_div_iff (hG : IsRegularlyVarying ρ G)
    (hρ : -1 < ρ) (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) μ) :
    Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 c) ↔
      Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 (c / Gamma (1 + ρ))) := by
  refine ⟨hG.tendsto_massFunction_div hμ, fun h ↦ ?_⟩
  simpa only [div_mul_cancel₀ c (Gamma_pos_of_pos (by linarith : 0 < 1 + ρ)).ne'] using
    hG.tendsto_laplaceTransform_inv_div h

/-- **Karamata's Tauberian theorem**, as `s ↓ 0` in the Laplace transform and `x → ∞` in the mass
function. Let `μ` be a measure on `ℝ≥0` whose exponential kernel is integrable at every positive
parameter, with mass function `U`, let `ρ > -1`, and let `L` be slowly varying, that is, regularly
varying with index `0`. Then, for every real `c`, `∫ e^{-sp} dμ / (s ^ (-ρ) L (1/s)) → c` as
`s ↓ 0` if and only if `U x / (x ^ ρ L x) → c / Γ(1 + ρ)` as `x → ∞`. Measurability of `L` is not
needed. -/
theorem tendsto_laplaceTransform_div_iff
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) μ) (hρ : -1 < ρ)
    {L : ℝ → ℝ} (hL : IsRegularlyVarying 0 L) :
    Tendsto (fun s ↦ laplaceTransform μ s / (s ^ (-ρ) * L s⁻¹)) (𝓝[>] 0) (𝓝 c) ↔
      Tendsto (fun x ↦ massFunction μ x / (x ^ ρ * L x)) atTop (𝓝 (c / Gamma (1 + ρ))) := by
  have hG : IsRegularlyVarying ρ fun x ↦ x ^ ρ * L x := by
    simpa using (isRegularlyVarying_rpow ρ).mul hL
  rw [← hG.tendsto_laplaceTransform_inv_div_iff hρ hμ, ← inv_atTop₀, ← Filter.map_inv,
    tendsto_map'_iff]
  refine tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, inv_inv, inv_rpow hx.le, rpow_neg hx.le]

/-- **Ratio form of Karamata's theorem.** If the mass function `U` of a measure on `ℝ≥0` is
regularly varying with index `ρ`, then `∫ e^{-p/x} dμ / U x → Γ(1 + ρ)` as `x → ∞`. When the
transform is known to satisfy `∫ e^{-p/x} dμ / G x → c > 0` instead, `U` is regularly varying by
`TauCeti.IsRegularlyVarying.tendsto_massFunction_div` and
`TauCeti.IsRegularlyVarying.of_tendsto_div`. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_inv_div_massFunction
    (h : IsRegularlyVarying ρ (massFunction μ)) :
    Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / massFunction μ x) atTop (𝓝 (Gamma (1 + ρ))) := by
  simpa using h.tendsto_laplaceTransform_inv_div (c := 1) <|
    tendsto_const_nhds.congr' (h.eventually_pos.mono fun x hx ↦ (div_self hx.ne').symm)

/-! ### Karamata's theorem at the origin -/

/-- For `G` regularly varying at `∞` with index `-ρ`, the function `x ↦ G x⁻¹` varies regularly at
`0` with index `ρ`. -/
private theorem IsRegularlyVarying.tendsto_inv_mul_div_inv (hG : IsRegularlyVarying (-ρ) G) {v : ℝ}
    (hv : 0 < v) : Tendsto (fun x ↦ G (x * v)⁻¹ / G x⁻¹) (𝓝[>] 0) (𝓝 (v ^ ρ)) := by
  have h := (hG.tendsto_div v⁻¹ (inv_pos.2 hv)).comp tendsto_inv_nhdsGT_zero
  rw [inv_rpow hv.le, rpow_neg hv.le, inv_inv] at h
  simpa only [Function.comp_def, mul_inv] using h

/-- The scales `x ↓ 0` at which the comparison function `x ↦ G x⁻¹` is positive. -/
private theorem IsRegularlyVarying.eventually_nhdsGT_zero (hG : IsRegularlyVarying (-ρ) G) :
    ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ 0 < G x⁻¹ :=
  eventually_mem_nhdsWithin.and (tendsto_inv_nhdsGT_zero.eventually hG.eventually_pos)

/-- First step of the domination at the origin. Let `U` be the mass function of a measure `μ` whose
exponential kernel is integrable at some parameter, and let `G` be positive near `∞`. If
`U s⁻¹ / G s` converges as `s → ∞`, then, up to a constant and the factor `e^{v/2}`, the mass
`U (s⁻¹ v)` is at most the value of `G` at some `y ∈ [x₀, s]` with `s / y ≤ max 1 v`, for all large
`s` and all `v > 0` at once. -/
private theorem exists_eventually_massFunction_inv_mul_le_mul
    (hG : ∀ᶠ s in atTop, 0 < G s) {t₀ : ℝ} (hμ : Integrable (fun p : ℝ≥0 ↦ exp (-(t₀ * p))) μ)
    (h : Tendsto (fun s ↦ massFunction μ s⁻¹ / G s) atTop (𝓝 c)) (x₀ : ℝ) :
    ∃ K ≥ 0, ∀ᶠ s in atTop, ∀ v > 0, ∃ y ≥ x₀, y ≤ s ∧ s / y ≤ max 1 v ∧
      massFunction μ (s⁻¹ * v) ≤ K * exp (2⁻¹ * v) * G y := by
  have := Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    (by fun_prop) (fun p : ℝ≥0 ↦ exp_pos (-(t₀ * (p : ℝ)))) hμ
  obtain ⟨a, ha, hμa⟩ : ∃ a, 0 ≤ a ∧ Integrable (fun p : ℝ≥0 ↦ exp (-(a * p))) μ :=
    ⟨max t₀ 0, le_max_right _ _, integrable_exp_neg_mul_of_le hμ (le_max_left _ _)⟩
  have hc : 0 ≤ c := ge_of_tendsto h <| hG.mono fun s hs ↦
    div_nonneg (massFunction_nonneg μ _) hs.le
  -- Beyond some `x₁ ≥ x₀`, the mass function is at most `(c + 1) G`.
  obtain ⟨x₁, ⟨hx₁, hx₁0⟩, hU⟩ := (((eventually_ge_atTop x₀).and (eventually_gt_atTop 0)).and
    (eventually_forall_ge_atTop.2 (hG.and (h.eventually_le_const (lt_add_one c))))).exists
  have hGx₁ := (hU x₁ le_rfl).1
  have hL := laplaceTransform_nonneg μ a
  have hU' {s v : ℝ} (hs : x₁ ≤ s) (hv : 0 < v) :
      massFunction μ s⁻¹ ≤ (c + 1 + laplaceTransform μ a / G x₁) * exp (2⁻¹ * v) * G s := by
    obtain ⟨hGs, hle⟩ := hU s hs
    calc massFunction μ s⁻¹ ≤ (c + 1 + 0) * 1 * G s := by simpa using (div_le_iff₀ hGs).1 hle
      _ ≤ _ := by gcongr <;> [positivity; exact one_le_exp (by positivity)]
  refine ⟨c + 1 + laplaceTransform μ a / G x₁, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop x₁, eventually_ge_atTop (2 * a)] with s hs hsa v hv
  have hs0 := hx₁0.trans_le hs
  rcases le_total v 1 with hv1 | hv1
  · refine ⟨s, hx₁.trans hs, le_rfl, (div_self hs0.ne').trans_le (le_max_left _ _), ?_⟩
    exact (monotone_massFunction μ
      (mul_le_of_le_one_right (inv_pos.2 hs0).le hv1)).trans (hU' hs hv)
  rcases le_total x₁ (s / v) with hvs | hvs
  · refine ⟨s / v, hx₁.trans hvs, div_le_self hs0.le hv1,
      (div_div_cancel₀ hs0.ne').trans_le (le_max_right _ _), ?_⟩
    simpa only [inv_div, div_eq_inv_mul v s] using hU' hvs hv
  · refine ⟨x₁, hx₁, hs, ((div_le_comm₀ hx₁0 hv).2 hvs).trans (le_max_right _ _), ?_⟩
    have has : a * s⁻¹ ≤ 2⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hs0]
      linarith
    calc massFunction μ (s⁻¹ * v) ≤ exp (a * (s⁻¹ * v)) * laplaceTransform μ a :=
          massFunction_le_exp_mul_laplaceTransform ha hμa _
      _ = (0 + laplaceTransform μ a / G x₁) * exp (a * s⁻¹ * v) * G x₁ := by
          rw [zero_add, mul_right_comm, div_mul_cancel₀ _ hGx₁.ne', mul_comm, mul_assoc a]
      _ ≤ _ := by gcongr; positivity

/-- **Domination at the origin.** Let `G` be measurable and regularly varying at `∞` with index
`-ρ`, and let `U` be the mass function of a measure `μ` whose exponential kernel is integrable at
some parameter. If `U s⁻¹ / G s` converges as `s → ∞`, then, for some `M`,
`U (s⁻¹ v) ≤ M (1 + (2 v) ^ (|ρ| + 1)) e^{v/2} G s` for all large `s` and all `v > 0` at once. -/
private theorem IsRegularlyVarying.exists_eventually_massFunction_inv_mul_le
    (hG : IsRegularlyVarying (-ρ) G) (hGm : Measurable G) {t₀ : ℝ}
    (hμ : Integrable (fun p : ℝ≥0 ↦ exp (-(t₀ * p))) μ)
    (h : Tendsto (fun s ↦ massFunction μ s⁻¹ / G s) atTop (𝓝 c)) :
    ∃ M : ℝ, ∀ᶠ s in atTop, ∀ v > 0,
      massFunction μ (s⁻¹ * v) ≤ M * (1 + (2 * v) ^ (|ρ| + 1)) * exp (2⁻¹ * v) * G s := by
  have hσ : 0 ≤ |ρ| + 1 := by positivity
  obtain ⟨x₀, hx₀, hpos, hpot⟩ := hG.exists_forall_le_mul_rpow_mul hGm (σ := |ρ| + 1)
    (by linarith [le_abs_self ρ]) one_lt_two
  obtain ⟨K, hK, hU⟩ :=
    exists_eventually_massFunction_inv_mul_le_mul hG.eventually_pos hμ h x₀
  refine ⟨K * 2, ?_⟩
  filter_upwards [hU] with s hs v hv
  obtain ⟨y, hy, hys, hsy, hle⟩ := hs v hv
  have hy0 := hx₀.trans_le hy
  have hGs := hpos s (hy.trans hys)
  have hmax : (s / y) ^ (|ρ| + 1) ≤ 1 + (2 * v) ^ (|ρ| + 1) := by
    refine (rpow_le_rpow (div_pos (hy0.trans_le hys) hy0).le hsy hσ).trans ?_
    rcases max_choice 1 v with hv1 | hv1 <;> rw [hv1]
    · rw [one_rpow]
      exact le_add_of_nonneg_right (by positivity)
    · exact (rpow_le_rpow hv.le (by linarith) hσ).trans (le_add_of_nonneg_left zero_le_one)
  calc massFunction μ (s⁻¹ * v) ≤ K * exp (2⁻¹ * v) * G y := hle
    _ ≤ K * exp (2⁻¹ * v) * (2 * (1 + (2 * v) ^ (|ρ| + 1)) * G s) := by
        gcongr
        exact (hpot y s hy hys).trans (by gcongr)
    _ = K * 2 * (1 + (2 * v) ^ (|ρ| + 1)) * exp (2⁻¹ * v) * G s := by ring

/-- **Karamata's theorem at the origin, Abelian half.** Let `μ` be a measure on `ℝ≥0` whose
exponential kernel is integrable at some parameter `t₀`, with mass function `U`, and let `G` be
measurable and regularly varying at `∞` with index `-ρ`. If `U (1/s) / G s → c` as `s → ∞`, then
`∫ e^{-sp} dμ / G s → c Γ(1 + ρ)`. For `ρ < 0` the hypothesis forces `c = 0`, as `U` is
nondecreasing. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_div_atTop (hG : IsRegularlyVarying (-ρ) G)
    (hGm : Measurable G) {t₀ : ℝ} (hμ : Integrable (fun p : ℝ≥0 ↦ exp (-(t₀ * p))) μ)
    (h : Tendsto (fun s ↦ massFunction μ s⁻¹ / G s) atTop (𝓝 c)) :
    Tendsto (fun s ↦ laplaceTransform μ s / G s) atTop (𝓝 (c * Gamma (1 + ρ))) := by
  have := Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    (by fun_prop) (fun p : ℝ≥0 ↦ exp_pos (-(t₀ * (p : ℝ)))) hμ
  obtain ⟨M, hM⟩ := hG.exists_eventually_massFunction_inv_mul_le hGm hμ h
  have key := tendsto_laplaceTransform_inv_div_of_le (μ := μ) (G := fun x ↦ G x⁻¹)
    hG.eventually_nhdsGT_zero
    (fun _ hv ↦ by simpa using TendstoNhdsWithinIoi.mul_const hv (tendsto_id (x := 𝓝[>] 0)))
    (fun _ hv ↦ hG.tendsto_inv_mul_div_inv hv)
    (integrableOn_mul_one_add_rpow_mul_exp_neg_mul M (σ := |ρ| + 1)
      (by linarith [abs_nonneg ρ]) (inv_pos.2 two_pos)) ?_
    (by simpa only [Function.comp_def, inv_inv] using h.comp tendsto_inv_nhdsGT_zero)
  · simpa only [Function.comp_def, inv_inv] using key.comp tendsto_inv_atTop_nhdsGT_zero
  · filter_upwards [tendsto_inv_nhdsGT_zero.eventually hM, hG.eventually_nhdsGT_zero]
      with x hx hGx v hv
    have hle := (div_le_iff₀ hGx.2).2 (hx v hv)
    rw [inv_inv] at hle
    refine (mul_le_mul_of_nonneg_right hle (exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← exp_add]
    ring_nf

/-- **Karamata's theorem at the origin, Tauberian half.** Let `μ` be a measure on `ℝ≥0` whose
exponential kernel is integrable at some parameter `t₀`, and let `G` be regularly varying at `∞`
with index `-ρ`. If `∫ e^{-sp} dμ / G s → c` as `s → ∞`, then the mass function `U` of `μ` satisfies
`U (1/s) / G s → c / Γ(1 + ρ)`. Measurability of `G` is not needed in this half. -/
theorem IsRegularlyVarying.tendsto_massFunction_inv_div (hG : IsRegularlyVarying (-ρ) G) {t₀ : ℝ}
    (hμ : Integrable (fun p : ℝ≥0 ↦ exp (-(t₀ * p))) μ)
    (h : Tendsto (fun s ↦ laplaceTransform μ s / G s) atTop (𝓝 c)) :
    Tendsto (fun s ↦ massFunction μ s⁻¹ / G s) atTop (𝓝 (c / Gamma (1 + ρ))) := by
  have key := tendsto_massFunction_div_of_tendsto (μ := μ) (G := fun x ↦ G x⁻¹)
    hG.eventually_nhdsGT_zero
    (fun _ hv ↦ by simpa using TendstoNhdsWithinIoi.mul_const hv (tendsto_id (x := 𝓝[>] 0)))
    (fun _ hv ↦ hG.tendsto_inv_mul_div_inv hv)
    (tendsto_inv_nhdsGT_zero.eventually <| (eventually_ge_atTop t₀).mono fun _ hs ↦
      integrable_exp_neg_mul_of_le hμ hs) (h.comp tendsto_inv_nhdsGT_zero)
  simpa only [Function.comp_def, inv_inv] using key.comp tendsto_inv_atTop_nhdsGT_zero

/-- **Karamata's Tauberian theorem at the origin.** Let `μ` be a measure on `ℝ≥0` whose exponential
kernel is integrable at some parameter `t₀`, with mass function `U`, and let `G` be measurable and
regularly varying at `∞` with index `-ρ`, where `ρ > -1`. Then, for every real `c`,
`∫ e^{-sp} dμ / G s → c` if and only if `U (1/s) / G s → c / Γ(1 + ρ)`, as `s → ∞`. Measurability of
`G` is used only to pass from the mass function to the transform. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_div_atTop_iff
    (hG : IsRegularlyVarying (-ρ) G) (hGm : Measurable G) (hρ : -1 < ρ) {t₀ : ℝ}
    (hμ : Integrable (fun p : ℝ≥0 ↦ exp (-(t₀ * p))) μ) :
    Tendsto (fun s ↦ laplaceTransform μ s / G s) atTop (𝓝 c) ↔
      Tendsto (fun s ↦ massFunction μ s⁻¹ / G s) atTop (𝓝 (c / Gamma (1 + ρ))) := by
  refine ⟨hG.tendsto_massFunction_inv_div hμ, fun h ↦ ?_⟩
  simpa only [div_mul_cancel₀ c (Gamma_pos_of_pos (by linarith : 0 < 1 + ρ)).ne'] using
    hG.tendsto_laplaceTransform_div_atTop hGm hμ h

/-- **Karamata's Tauberian theorem at the origin**, as `s → ∞` in the Laplace transform and `x ↓ 0`
in the mass function. Let `μ` be a measure on `ℝ≥0` whose exponential kernel is integrable at some
parameter `t₀`, with mass function `U`, let `ρ > -1`, and let `L` be measurable and slowly varying,
that is, regularly varying with index `0`. Then, for every real `c`,
`∫ e^{-sp} dμ / (s ^ (-ρ) L s) → c` as `s → ∞` if and only if `U x / (x ^ ρ L (1/x)) → c / Γ(1 + ρ)`
as `x ↓ 0`. -/
theorem tendsto_laplaceTransform_div_atTop_iff {t₀ : ℝ}
    (hμ : Integrable (fun p : ℝ≥0 ↦ exp (-(t₀ * p))) μ) (hρ : -1 < ρ)
    {L : ℝ → ℝ} (hLm : Measurable L) (hL : IsRegularlyVarying 0 L) :
    Tendsto (fun s ↦ laplaceTransform μ s / (s ^ (-ρ) * L s)) atTop (𝓝 c) ↔
      Tendsto (fun x ↦ massFunction μ x / (x ^ ρ * L x⁻¹)) (𝓝[>] 0)
        (𝓝 (c / Gamma (1 + ρ))) := by
  have hG : IsRegularlyVarying (-ρ) fun s ↦ s ^ (-ρ) * L s := by
    simpa using (isRegularlyVarying_rpow (-ρ)).mul hL
  rw [hG.tendsto_laplaceTransform_div_atTop_iff (by fun_prop) hρ hμ, ← inv_atTop₀,
    ← Filter.map_inv, tendsto_map'_iff]
  refine tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  simp only [Function.comp_apply, inv_inv, inv_rpow hs.le, rpow_neg hs.le]

end TauCeti
