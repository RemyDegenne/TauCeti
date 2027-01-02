/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.Symmetry
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Gaussian integration by parts

This file proves Gaussian integration by parts for any mean and variance, for test functions with
values in a normed space. The test function `g` is an indefinite integral of a function `g'`, up to
equality almost everywhere, and the only integrability assumption is that `g'` is integrable for the
Gaussian law: the centered first moment of `g` is then finite. Differentiable functions with
integrable derivative are a special case.
Real-valued and standard-normal forms are recorded as corollaries, as is a parametric form that
integrates the identity against an s-finite measure in an auxiliary variable.
It also records the identity for the composition with an affine map, and the first moments about the
mean over half-lines, which are the identity for the indicator functions of half-lines.
For continuously differentiable functions `Φ` (bounded, with bounded derivative) and `g` (with
bounded derivative), it also proves a Gaussian integration-by-parts identity under a
trigonometric rotation.

## Main results

* `TauCeti.Probability.integral_sub_smul_eq_smul_integral_gaussianReal_of_ae_eq_add_integral`:
  `E[(Z - m) g(Z)] = v E[g'(Z)]` for `Z ~ N(m, v)` and an indefinite integral `g` of `g'`.
* `TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal`: the same identity for
  a differentiable function `g` and its derivative.
* `TauCeti.Probability.lintegral_indicator_uIoc_gaussianReal`: the integral of `|x - m|` under
  `N(m, v)` over the points `x` that `t` separates from `m` is `v φ(t)`, with `φ` the density.

## Implementation notes

The increment of `g` between `m` and `x` is the integral of `g'` over the points `t` that separate
`x` from `m`, with a sign. Hence `E[(Z - m) g(Z)]` is a double integral, and Fubini's theorem
reduces the identity to `TauCeti.Probability.lintegral_indicator_uIoc_gaussianReal`.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/Probability/Distributions/Gaussian/IntegrationByParts.lean`, declaration
`ProbabilityTheory.integral_sub_smul_eq_smul_integral_gaussianReal_of_integral_eq_sub`, and file
`LMLExplore/Probability/Distributions/Gaussian/Real.lean`, declaration
`MeasureTheory.Integrable.locallyIntegrable_of_gaussianReal`. Here the test function agrees with an
indefinite integral almost everywhere only, and the integral of `|x - m|` over the points that are
separated from `m` is computed in `[0, ∞]`.
-/

public section

open MeasureTheory ProbabilityTheory
open Real Set
open scoped NNReal ENNReal

namespace TauCeti.Probability

/-- The first moment of `N(m, v)` about its mean over a right half-line:
`∫ x in Ioi t, (x - m) ∂N(m, v) = v φ(t)`, with `φ` the density. This is Gaussian integration by
parts for the indicator function of the half-line. At zero variance both sides vanish. -/
theorem setIntegral_Ioi_sub_gaussianReal (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ x in Set.Ioi t, (x - m) ∂gaussianReal m v = v * gaussianPDFReal m v t := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, ← integral_indicator measurableSet_Ioi, integral_dirac]
    simp [Set.indicator_apply]
  have hint := integrable_sub_gaussianReal m v
  rw [setIntegral_gaussianReal_eq_setIntegral_smul hv measurableSet_Ioi]
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ -(v * gaussianPDFReal m v x))
      (gaussianPDFReal m v x • (x - m)) x := by
    convert ((hasDerivAt_gaussianPDFReal m v x).const_mul (v : ℝ)).neg using 1
    rw [smul_eq_mul]
    field_simp
  have hlim : Filter.Tendsto (fun x ↦ -(v * gaussianPDFReal m v x)) Filter.atTop (nhds 0) := by
    simpa using (((tendsto_gaussianPDFReal_cocompact m v).mono_left
      atTop_le_cocompact).const_mul (v : ℝ)).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x)
    ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).1 hint).integrableOn hlim]
  ring

/-- The first moment of `N(m, v)` about its mean over a left half-line:
`∫ x in Iic t, (x - m) ∂N(m, v) = -v φ(t)`, with `φ` the density. At zero variance both sides
vanish. -/
theorem setIntegral_Iic_sub_gaussianReal (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ x in Set.Iic t, (x - m) ∂gaussianReal m v = -(v * gaussianPDFReal m v t) := by
  have hzero : (∫ x, x - m ∂gaussianReal m v) = 0 := by
    simpa using integral_sub_pow_two_mul_add_one_gaussianReal m v 0
  have hint := integrable_sub_gaussianReal m v
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := t) hint.integrableOn hint.integrableOn
  rw [setIntegral_Ioi_sub_gaussianReal, hzero] at hsum
  linarith

/-- The integral of `|x - m|` under `N(m, v)` over the points `x` that `t` separates from `m` is
`v` times the density at `t`. -/
theorem lintegral_indicator_uIoc_gaussianReal (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫⁻ x, (uIoc m x).indicator (fun _ ↦ ENNReal.ofReal |x - m|) t ∂gaussianReal m v =
      v * gaussianPDF m v t := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have := nullSingletonClass_gaussianReal (μ := m) hv
  have hint := integrable_sub_gaussianReal m v
  have hv0 : (v : ℝ≥0∞) * gaussianPDF m v t = ENNReal.ofReal (v * gaussianPDFReal m v t) := by
    rw [ENNReal.ofReal_mul v.coe_nonneg, ENNReal.ofReal_coe_nnreal, gaussianPDF]
  rw [hv0]
  rcases lt_or_ge m t with hmt | htm
  · -- To the right of `m`, `t` separates `x` from `m` when `t ≤ x`.
    have hind (x : ℝ) : (uIoc m x).indicator (fun _ ↦ ENNReal.ofReal |x - m|) t =
        (Ici t).indicator (fun x ↦ ENNReal.ofReal (x - m)) x := by
      by_cases hx : t ≤ x
      · rw [indicator_of_mem (mem_uIoc.2 (Or.inl ⟨hmt, hx⟩)), indicator_of_mem (mem_Ici.2 hx),
          abs_of_nonneg (by linarith)]
      · rw [indicator_of_notMem (by simp [mem_uIoc, hx, hmt.not_ge]),
          indicator_of_notMem (by simpa using hx)]
    simp only [hind]
    rw [lintegral_indicator measurableSet_Ici, ← setLIntegral_congr Ioi_ae_eq_Ici,
      ← setIntegral_Ioi_sub_gaussianReal, ofReal_integral_eq_lintegral_ofReal hint.integrableOn]
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
      sub_nonneg.2 (hmt.trans hx).le)
  · -- To the left of `m`, `t` separates `x` from `m` when `x < t`.
    have hind (x : ℝ) : (uIoc m x).indicator (fun _ ↦ ENNReal.ofReal |x - m|) t =
        (Iio t).indicator (fun x ↦ ENNReal.ofReal (-(x - m))) x := by
      by_cases hx : x < t
      · rw [indicator_of_mem (mem_uIoc.2 (Or.inr ⟨hx, htm⟩)), indicator_of_mem (mem_Iio.2 hx),
          abs_of_nonpos (by linarith)]
      · rw [indicator_of_notMem (by simp [mem_uIoc, hx, htm.not_gt]),
          indicator_of_notMem (by simpa using hx)]
    simp only [hind]
    rw [lintegral_indicator measurableSet_Iio, setLIntegral_congr Iio_ae_eq_Iic,
      ← neg_neg ((v : ℝ) * _), ← setIntegral_Iic_sub_gaussianReal, ← integral_neg]
    refine (ofReal_integral_eq_lintegral_ofReal hint.neg.integrableOn ?_).symm
    exact (ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun x hx ↦
      neg_nonneg.2 (sub_nonpos.2 (le_trans hx htm)))

/-- A function that is integrable for a real Gaussian law of nonzero variance is locally
integrable for the Lebesgue measure. -/
theorem _root_.MeasureTheory.Integrable.locallyIntegrable_of_gaussianReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℝ} {v : ℝ≥0} {f : ℝ → E}
    (hf : Integrable f (gaussianReal m v)) (hv : v ≠ 0) : LocallyIntegrable f := by
  have hc : Continuous fun x ↦ (gaussianPDFReal m v x)⁻¹ :=
    (lipschitzWith_gaussianPDFReal m v).continuous.inv₀ fun x ↦ (gaussianPDFReal_pos m v x hv).ne'
  refine (((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    hv).1 hf).locallyIntegrable.continuous_smul hc).congr (.of_forall fun x ↦ ?_)
  exact inv_smul_smul₀ (gaussianPDFReal_pos m v x hv).ne' (f x)

/-- The function of `x` and `t` with value `|x - m|` if `t` separates `x` from `m`, and `0`
otherwise, is measurable. -/
private theorem measurable_indicator_uIoc (m : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ (uIoc m p.1).indicator (fun _ ↦ |p.1 - m|) p.2 := by
  have h : MeasurableSet {p : ℝ × ℝ | p.2 ∈ uIoc m p.1} := by
    simpa [uIoc] using measurableSet_region_between_oc (measurable_const.min measurable_id)
      (measurable_const.max measurable_id) MeasurableSet.univ
  exact Measurable.indicator (f := fun p : ℝ × ℝ ↦ |p.1 - m|) (by fun_prop) h

/-- The real form of `lintegral_indicator_uIoc_gaussianReal`. -/
private theorem integral_indicator_uIoc_gaussianReal (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ x, (uIoc m x).indicator (fun _ ↦ |x - m|) t ∂gaussianReal m v =
      v * gaussianPDFReal m v t := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) t)
    (measurable_indicator_uIoc m |>.comp measurable_prodMk_right).aestronglyMeasurable]
  have h (x : ℝ) : ENNReal.ofReal ((uIoc m x).indicator (fun _ ↦ |x - m|) t) =
      (uIoc m x).indicator (fun _ ↦ ENNReal.ofReal |x - m|) t := by
    by_cases hx : t ∈ uIoc m x <;> simp [hx]
  simp only [h]
  rw [lintegral_indicator_uIoc_gaussianReal, ENNReal.toReal_mul, toReal_gaussianPDF,
    ENNReal.coe_toReal]

/-- If `g'` is integrable under `N(m, v)`, `v ≠ 0`, then `|x - m| • g' t` is integrable over the
pairs `(x, t)` such that `t` separates `x` from `m`, for the product of `N(m, v)` and the Lebesgue
measure. -/
private theorem integrable_indicator_uIoc_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {g' : ℝ → E} (hg' : Integrable g' (gaussianReal m v)) :
    Integrable (fun p : ℝ × ℝ ↦ (uIoc m p.1).indicator (fun _ ↦ |p.1 - m|) p.2 • g' p.2)
      ((gaussianReal m v).prod volume) := by
  have hk := measurable_indicator_uIoc m
  have hk0 (x t : ℝ) : 0 ≤ (uIoc m x).indicator (fun _ ↦ |x - m|) t :=
    indicator_nonneg (fun _ _ ↦ abs_nonneg _) t
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (uIoc m p.1).indicator (fun _ ↦ |p.1 - m|) p.2 • g' p.2)
      ((gaussianReal m v).prod volume) :=
    hk.aestronglyMeasurable.smul
      (hg'.aestronglyMeasurable.mono_ac (gaussianReal_absolutelyContinuous' m hv)).comp_snd
  refine (integrable_prod_iff' hm).2 ⟨.of_forall fun t ↦ Integrable.smul_const ?_ (g' t), ?_⟩
  · refine (integrable_sub_gaussianReal m v).mono
      (hk.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simpa using norm_indicator_le_norm_self (fun _ ↦ |x - m|) t
  · simp_rw [norm_smul, Real.norm_of_nonneg (hk0 _ _), integral_mul_const,
      integral_indicator_uIoc_gaussianReal, mul_assoc]
    exact ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).1
      hg'.norm).const_mul _

/-- **Gaussian integration by parts** for an indefinite integral. Let `g'` be integrable under
`N(m, v)`, and let `g` agree almost everywhere with an indefinite integral of `g'`. Then the
centered first moment of `g` under `N(m, v)` is `v` times the expectation of `g'`. At zero variance
both sides vanish. -/
theorem integral_sub_smul_eq_smul_integral_gaussianReal_of_ae_eq_add_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℝ} {v : ℝ≥0} {g g' : ℝ → E} {a : ℝ} {C : E}
    (hg : ∀ᵐ x, g x = C + ∫ t in a..x, g' t) (hg' : Integrable g' (gaussianReal m v)) :
    ∫ x, (x - m) • g x ∂gaussianReal m v = (v : ℝ) • ∫ x, g' x ∂gaussianReal m v := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  let k (x t : ℝ) : ℝ := (uIoc m x).indicator (fun _ ↦ |x - m|) t
  have hk : Integrable (Function.uncurry fun x t ↦ k x t • g' t) ((gaussianReal m v).prod volume) :=
    integrable_indicator_uIoc_smul m hv hg'
  have hloc := (hg'.locallyIntegrable_of_gaussianReal hv).intervalIntegrable
  have hk_integral (x : ℝ) : ∫ t, k x t • g' t = (x - m) • ∫ t in m..x, g' t := by
    have h (t : ℝ) : k x t • g' t = (uIoc m x).indicator (fun t ↦ |x - m| • g' t) t := by
      by_cases ht : t ∈ uIoc m x <;> simp [k, ht]
    simp_rw [h]
    rw [integral_indicator measurableSet_uIoc, integral_smul,
      intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_smul]
    split_ifs with hmx
    · rw [abs_of_nonneg (sub_nonneg.2 hmx), mul_one]
    · rw [abs_of_nonpos (sub_nonpos.2 (le_of_not_ge hmx)), mul_neg_one]
  -- The constant `D` is the value at `m` of the indefinite integral; it does not contribute.
  let D := C + ∫ t in a..m, g' t
  have hgk : ∀ᵐ x ∂gaussianReal m v, (x - m) • g x = (x - m) • D + ∫ t, k x t • g' t := by
    filter_upwards [(gaussianReal_absolutelyContinuous m hv).ae_le hg] with x hx
    rw [hk_integral, hx, ← smul_add, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (hloc a m) (hloc m x)]
  have hzero : ∫ x, x - m ∂gaussianReal m v = 0 := by
    simpa using integral_sub_pow_two_mul_add_one_gaussianReal m v 0
  have hki : Integrable (fun x ↦ ∫ t, k x t • g' t) (gaussianReal m v) := hk.integral_prod_left
  calc ∫ x, (x - m) • g x ∂gaussianReal m v
      = ∫ x, (∫ t, k x t • g' t) ∂gaussianReal m v := by
        rw [integral_congr_ae hgk, integral_add ((integrable_sub_gaussianReal m v).smul_const D)
          hki, integral_smul_const, hzero, zero_smul, zero_add]
    _ = ∫ t, ∫ x, k x t • g' t ∂gaussianReal m v := integral_integral_swap hk
    _ = (v : ℝ) • ∫ x, g' x ∂gaussianReal m v := by
        simp_rw [k, integral_smul_const, integral_indicator_uIoc_gaussianReal, mul_smul]
        rw [integral_smul, integral_gaussianReal_eq_integral_smul hv]

/-- **Gaussian integration by parts** for vector-valued test functions. For a differentiable
function whose derivative is integrable under `gaussianReal μ v`, its centered first moment is `v`
times the expectation of its derivative. At zero variance both sides vanish. -/
theorem integral_sub_smul_eq_smul_integral_deriv_gaussianReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : ℝ) (v : ℝ≥0) (f : ℝ → E)
    (hf : Differentiable ℝ f) (hdf : Integrable (deriv f) (gaussianReal μ v)) :
    ∫ x, (x - μ) • f x ∂(gaussianReal μ v) =
      (v : ℝ) • ∫ x, deriv f x ∂(gaussianReal μ v) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  refine integral_sub_smul_eq_smul_integral_gaussianReal_of_ae_eq_add_integral (a := 0) (C := f 0)
    (.of_forall fun x ↦ ?_) hdf
  rw [intervalIntegral.integral_deriv_eq_sub (fun y _ ↦ hf y)
    ((hdf.locallyIntegrable_of_gaussianReal hv).intervalIntegrable 0 x), add_sub_cancel]

/-- **Gaussian integration by parts with a parameter.** For a family of differentiable test
functions `g y`, Gaussian integration by parts in the second variable holds after integrating
against an s-finite measure `ν` in the first variable, provided both integrands are integrable for
the product measure `ν.prod (gaussianReal a v)`. -/
theorem integral_prod_gaussianReal_sub_smul_eq_smul_integral_deriv {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure α} [SFinite ν]
    (a : ℝ) (v : ℝ≥0) (g : α → ℝ → E)
    (hg : ∀ y, Differentiable ℝ (g y))
    (h₁ : Integrable (fun p ↦ (p.2 - a) • g p.1 p.2) (ν.prod (gaussianReal a v)))
    (h₂ : Integrable (fun p ↦ deriv (g p.1) p.2) (ν.prod (gaussianReal a v))) :
    ∫ p, (p.2 - a) • g p.1 p.2 ∂(ν.prod (gaussianReal a v)) =
      (v : ℝ) • ∫ p, deriv (g p.1) p.2 ∂(ν.prod (gaussianReal a v)) := by
  rw [integral_prod _ h₁, integral_prod _ h₂, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [h₂.prod_right_ae] with y hy
  exact integral_sub_smul_eq_smul_integral_deriv_gaussianReal a v (g y) (hg y) hy

/-- **Gaussian integration by parts** for real test functions. -/
theorem integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    (μ : ℝ) (v : ℝ≥0) (f : ℝ → ℝ)
    (hf : Differentiable ℝ f)
    (hdf : Integrable (deriv f) (gaussianReal μ v)) :
    ∫ x, (x - μ) * f x ∂(gaussianReal μ v) =
      (v : ℝ) * ∫ x, deriv f x ∂(gaussianReal μ v) :=
  integral_sub_smul_eq_smul_integral_deriv_gaussianReal μ v f hf hdf

/-- For the standard Gaussian, a differentiable test function satisfies Stein's identity whenever
its derivative is integrable. -/
theorem integral_mul_eq_integral_deriv_gaussianReal (f : ℝ → ℝ)
    (hf : Differentiable ℝ f)
    (hdf : Integrable (deriv f) (gaussianReal 0 1)) :
    ∫ x, x * f x ∂(gaussianReal 0 1) =
      ∫ x, deriv f x ∂(gaussianReal 0 1) := by
  simpa using
    (integral_sub_mul_eq_mul_integral_deriv_gaussianReal
      (μ := 0) (v := 1) f hf hdf)

/-- Gaussian integration by parts for `x * f (a + s * x)` under the standard law, for a
differentiable function `f` with bounded derivative. -/
theorem integral_mul_comp_affine_gaussianReal {f : ℝ → ℝ} {B : ℝ}
    (hf : Differentiable ℝ f) (hB : ∀ x, |deriv f x| ≤ B) (a s : ℝ) :
    ∫ v, v * f (a + s * v) ∂(gaussianReal 0 1) =
      s * ∫ v, deriv f (a + s * v) ∂(gaussianReal 0 1) := by
  have hd (v : ℝ) : HasDerivAt (fun v ↦ f (a + s * v)) (s * deriv f (a + s * v)) v := by
    have h : HasDerivAt (fun v : ℝ ↦ a + s * v) s v := by
      simpa using ((hasDerivAt_id v).const_mul s).const_add a
    simpa [mul_comm, Function.comp_def] using (hf (a + s * v)).hasDerivAt.comp v h
  have hder : deriv (fun v ↦ f (a + s * v)) = fun v ↦ s * deriv f (a + s * v) :=
    funext fun v ↦ (hd v).deriv
  have hi : Integrable (fun v ↦ deriv f (a + s * v)) (gaussianReal 0 1) :=
    .of_bound ((measurable_deriv f).comp (by fun_prop)).aestronglyMeasurable B
      (.of_forall fun v ↦ hB _)
  rw [integral_mul_eq_integral_deriv_gaussianReal _ (fun v ↦ (hd v).differentiableAt)
    (by simpa only [hder] using hi.const_mul s), hder, integral_const_mul]

private theorem integral_gaussian_reflection_rot (θ : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (hF : Continuous fun p : ℝ × ℝ =>
      F (cos θ * p.1 + sin θ * p.2) p.1 (-p.2)) :
    (∫ p, F p.1 (cos θ * p.1 + sin θ * p.2) (-sin θ * p.1 + cos θ * p.2)
      ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1))) =
    ∫ p, F (cos θ * p.1 + sin θ * p.2) p.1 (-p.2)
      ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
  have hchange := (measurePreserving_reflection_gaussianReal θ).hasLaw.integral_comp
    hF.aestronglyMeasurable
  have hrot (p : ℝ × ℝ) :
      cos θ * (cos θ * p.1 + sin θ * p.2) +
        sin θ * (sin θ * p.1 - cos θ * p.2) = p.1 := by
    linear_combination p.1 * (cos_sq_add_sin_sq θ)
  convert hchange using 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [Function.comp_def, hrot]
  congr 1
  ring

private theorem integrable_rot_first_moment {Φ g : ℝ → ℝ} {A L : ℝ}
    (hΦ : Continuous Φ) (hg : Continuous g) (hΦb : ∀ x, |Φ x| ≤ A)
    (hgb : ∀ x, |g x| ≤ L) (c s : ℝ) :
    Integrable (fun q : ℝ × ℝ => -(g q.1 * (q.2 * Φ (c * q.1 + s * q.2))))
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hΦb 0)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hgb 0)
  refine ((integrable_abs_add_abs_gaussianReal 0 0 1 1).const_mul (A * L)).mono'
    (by fun_prop) (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs]
  simp only [abs_neg, abs_mul]
  calc
    |g q.1| * (|q.2| * |Φ (c * q.1 + s * q.2)|) ≤ L * (|q.2| * A) := by
      gcongr <;> first | exact hgb _ | exact hΦb _
    _ = A * L * |q.2| := by ring
    _ ≤ A * L * (|q.1| + |q.2|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (mul_nonneg hA0 hL0)

/-- For independent standard Gaussians `X` and `Y`, bounded continuously differentiable `Φ` with
bounded derivative, and continuously differentiable `g` with bounded derivative, Gaussian
integration by parts gives
`E[Φ(X) g'(cos θ * X + sin θ * Y) (-sin θ * X + cos θ * Y)] =
  -sin θ * E[Φ'(X) g'(cos θ * X + sin θ * Y)]`. -/
theorem integral_mul_deriv_rot_gaussianReal {Φ g : ℝ → ℝ} {A B L : ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦb : ∀ x, |Φ x| ≤ A)
    (hΦdb : ∀ x, |deriv Φ x| ≤ B) (hg : ContDiff ℝ 1 g)
    (hdg : ∀ x, |deriv g x| ≤ L) (θ : ℝ) :
    ∫ p, Φ p.1 *
      (deriv g (cos θ * p.1 + sin θ * p.2) * (-sin θ * p.1 + cos θ * p.2))
        ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) =
      -sin θ * ∫ p, deriv Φ p.1 * deriv g (cos θ * p.1 + sin θ * p.2)
        ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
  set c := cos θ
  set s := sin θ
  let H : ℝ × ℝ → ℝ := fun q =>
    -(deriv g q.1 * (q.2 * Φ (c * q.1 + s * q.2)))
  have hHint : Integrable H (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
    exact integrable_rot_first_moment hΦ.continuous (by fun_prop) hΦb hdg c s
  let K : ℝ × ℝ → ℝ := fun q => deriv g q.1 * deriv Φ (c * q.1 + s * q.2)
  have hKint : Integrable K (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
    have hL0 : 0 ≤ L := (abs_nonneg _).trans (hdg 0)
    refine Integrable.of_bound (by fun_prop) (L * B) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hdg _) (hΦdb _) (abs_nonneg _) hL0
  -- Integrate by parts in the second coordinate, then apply Fubini to both integrands.
  have hinner : ∀ u : ℝ, ∫ v, H (u, v) ∂(gaussianReal 0 1) =
      -s * (deriv g u * ∫ v, deriv Φ (c * u + s * v) ∂(gaussianReal 0 1)) := by
    intro u
    have hform : ∀ v : ℝ, H (u, v) = -(deriv g u) * (v * Φ (c * u + s * v)) := by
      intro v
      simp only [H]
      ring
    simp_rw [hform]
    rw [integral_const_mul,
      integral_mul_comp_affine_gaussianReal (hΦ.differentiable one_ne_zero) hΦdb (c * u) s]
    ring
  calc
    _ = ∫ p, H p ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
      convert integral_gaussian_reflection_rot θ
        (fun x y z ↦ Φ x * (deriv g y * z)) (by fun_prop) using 1
      apply integral_congr_ae
      filter_upwards with p
      dsimp [H]
      ring
    _ = -s * ∫ p, K p ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
      rw [integral_prod _ hHint]
      simp_rw [hinner]
      rw [integral_const_mul]
      congr 1
      rw [integral_prod _ hKint]
      simp only [K]
      exact integral_congr_ae (ae_of_all _ fun u ↦ (integral_const_mul _ _).symm)
    _ = -s * ∫ p, deriv Φ p.1 * deriv g (c * p.1 + s * p.2)
          ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
      congr 1
      convert (integral_gaussian_reflection_rot θ
        (fun x y _ ↦ deriv Φ x * deriv g y) (by fun_prop)).symm using 1
      apply integral_congr_ae
      filter_upwards with p
      dsimp [K]
      ring

end TauCeti.Probability
