/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.MMD.Statistic
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The centred kernel of a law

The *centred kernel* of `k : X → X → ℝ` under a probability measure `P` is

`k_P(x, y) = k(x, y) - E k(x, X) - E k(X, y) + E k(X, X')`

for independent `X` and `X'` of law `P` (`TauCeti.centeredKernel`). It has mean zero in `x` under
`P`. For a positive-definite kernel with feature map `Φ` and mean embedding `m`, it is the kernel
`k_P(x, y) = ⟪Φ x - m P, Φ y - m P⟫` of the centred features, so it is positive definite, and the
squared maximum mean discrepancy from `P` is its double integral, `MMD(μ, P)² = ∫∫ k_P dμ dμ`.

The centred kernel is the kernel of the limit laws of the MMD statistics when both samples have law
`P`. The kernel on pairs `TauCeti.mmdKernel` of these statistics does not change when a symmetric
`k` is replaced by its centred kernel (`TauCeti.mmdKernel_centeredKernel`).

## Main definitions

* `TauCeti.centeredKernel P k`: the kernel `k` centred under `P`.

## Main results

* `TauCeti.centeredKernel_comm`, `TauCeti.abs_centeredKernel_le`, `Measurable.centeredKernel`,
  `Continuous.centeredKernel`: the centred kernel of a symmetric, bounded, measurable or continuous
  kernel has the same property, the continuity being for bounded kernels on first-countable spaces
  and finite measures.
* `TauCeti.integral_centeredKernel`: the centred kernel has mean zero in its first variable.
* `TauCeti.centeredKernel_inner`, `Matrix.PosSemidef.centeredKernel_eq_inner`: the centred kernel
  is the inner product of the centred features.
* `Matrix.PosSemidef.centeredKernel`: the centred kernel of a positive-definite kernel is positive
  definite.
* `Matrix.PosSemidef.mmd_sq_eq_integral_centeredKernel`: `MMD(μ, P)² = ∫∫ k_P dμ dμ`.

## References

* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf and A. Smola, *A kernel two-sample test*,
  J. Mach. Learn. Res. 13 (2012), 723–773, where the centred kernel gives the limit law of the
  statistics under the null hypothesis.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/MeasureTheory/Measure/MaximumMeanDiscrepancy.lean`, declarations
`MeasureTheory.centeredKernel`, `MeasureTheory.centeredKernel_comm`,
`MeasureTheory.abs_centeredKernel_le`, `MeasureTheory.measurable_centeredKernel`,
`MeasureTheory.continuous_centeredKernel` and `MeasureTheory.mmdSq_eq`, themselves adapted from
`RemyDegenne/Ramdas2026Complete`. There the squared MMD is defined as the double integral of the
centred kernel. Here it is the square of `Matrix.PosSemidef.mmd`, and the double integral is a
theorem, proved with the feature map.
-/

public section

noncomputable section

open Function MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {P : Measure X}

/-- The *centred kernel* of `k` under the measure `P`,
`k_P(x, y) = k(x, y) - ∫ k(x, y') dP(y') - ∫ k(x', y) dP(x') + ∫∫ k(x', y') dP(y') dP(x')`. -/
def centeredKernel (P : Measure X) (k : X → X → ℝ) (x y : X) : ℝ :=
  k x y - ∫ y', k x y' ∂P - ∫ x', k x' y ∂P + ∫ x', ∫ y', k x' y' ∂P ∂P

/-- The defining formula of `centeredKernel`. -/
theorem centeredKernel_def (P : Measure X) (k : X → X → ℝ) (x y : X) :
    centeredKernel P k x y =
      k x y - ∫ y', k x y' ∂P - ∫ x', k x' y ∂P + ∫ x', ∫ y', k x' y' ∂P ∂P :=
  (rfl)

/-- The two partial means of a symmetric kernel agree. -/
private theorem integral_comm_of_symm (hk : ∀ x y, k x y = k y x) (P : Measure X) (x : X) :
    ∫ x', k x' x ∂P = ∫ y', k x y' ∂P :=
  integral_congr_ae (.of_forall fun z ↦ hk z x)

/-- The centred kernel of a symmetric kernel is symmetric. -/
theorem centeredKernel_comm (hk : ∀ x y, k x y = k y x) (P : Measure X) (x y : X) :
    centeredKernel P k x y = centeredKernel P k y x := by
  rw [centeredKernel_def, centeredKernel_def, hk x y, integral_comm_of_symm hk,
    integral_comm_of_symm hk]
  ring

/-- Under a Dirac mass at `a` the centred kernel is `k(x, y) - k(x, a) - k(a, y) + k(a, a)`. In
particular it vanishes when `x = a` or `y = a`. -/
@[simp]
theorem centeredKernel_dirac [MeasurableSingletonClass X] (k : X → X → ℝ) (a x y : X) :
    centeredKernel (Measure.dirac a) k x y = k x y - k x a - k a y + k a a := by
  simp [centeredKernel_def]

/-- **The centred kernel has mean zero.** For a probability measure `P` and a section
`x ↦ k(x, y)` integrable for `P`, the mean of `x ↦ k_P(x, y)` under `P` is `0`. -/
theorem integral_centeredKernel [IsProbabilityMeasure P] {y : X}
    (hy : Integrable (fun x ↦ k x y) P) : ∫ x, centeredKernel P k x y ∂P = 0 := by
  set c := ∫ x', ∫ y', k x' y' ∂P ∂P - ∫ x', k x' y ∂P with hc
  have h (x : X) : centeredKernel P k x y = k x y - ∫ y', k x y' ∂P + c := by
    rw [centeredKernel_def]
    ring
  simp only [h]
  by_cases hi : Integrable (fun x ↦ ∫ y', k x y' ∂P) P
  · have hsub : Integrable (fun x ↦ k x y - ∫ y', k x y' ∂P) P := hy.sub hi
    rw [integral_add hsub (integrable_const c), integral_sub hy hi]
    simp [hc]
  · -- If the partial mean is not integrable then neither is `x ↦ k_P(x, y)`, and its mean is `0`.
    refine integral_undef fun h' ↦ hi ?_
    simpa [Pi.sub_def] using hy.sub (h'.sub (integrable_const c))

/-- Centring a symmetric kernel does not change the kernel on pairs of the MMD statistics. -/
theorem mmdKernel_centeredKernel (hk : ∀ x y, k x y = k y x) (P : Measure X) (z z' : X × X) :
    mmdKernel (centeredKernel P k) z z' = mmdKernel k z z' := by
  simp only [mmdKernel_def, centeredKernel_def, integral_comm_of_symm hk]
  ring

/-- The centred kernel, under a probability measure, of a kernel bounded by `C` is bounded by
`4 * C`. -/
theorem abs_centeredKernel_le [IsProbabilityMeasure P] {C : ℝ} (hC : ∀ x y, |k x y| ≤ C)
    (x y : X) : |centeredKernel P k x y| ≤ 4 * C := by
  have h (f : X → ℝ) (hf : ∀ z, |f z| ≤ C) : |∫ z, f z ∂P| ≤ C := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := P) (f := f)
      (.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hf z))
  have h0 := abs_le.1 (hC x y)
  have h1 := abs_le.1 (h _ (hC x))
  have h2 := abs_le.1 (h _ fun z ↦ hC z y)
  have h3 := abs_le.1 (h _ fun z ↦ h _ (hC z))
  rw [centeredKernel_def]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The centred kernel of a measurable kernel is measurable. -/
theorem _root_.Measurable.centeredKernel [SFinite P] (hk : Measurable (uncurry k)) :
    Measurable (uncurry (centeredKernel P k)) := by
  have h1 : Measurable fun x ↦ ∫ y', k x y' ∂P :=
    hk.stronglyMeasurable.integral_prod_right.measurable
  have h2 : Measurable fun y ↦ ∫ x', k x' y ∂P :=
    hk.stronglyMeasurable.integral_prod_left.measurable
  simp only [uncurry_def, centeredKernel_def]
  exact ((hk.sub (h1.comp measurable_fst)).sub (h2.comp measurable_snd)).add_const _

/-- The centred kernel, under a finite measure, of a bounded jointly continuous kernel on a
first-countable space is jointly continuous. -/
theorem _root_.Continuous.centeredKernel [TopologicalSpace X] [FirstCountableTopology X]
    [OpensMeasurableSpace X] [IsFiniteMeasure P] (hk : Continuous (uncurry k)) {C : ℝ}
    (hC : ∀ x y, |k x y| ≤ C) : Continuous (uncurry (centeredKernel P k)) := by
  have h1 : Continuous fun x ↦ ∫ y', k x y' ∂P :=
    continuous_of_dominated
      (fun x ↦ (hk.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x ↦ .of_forall fun z ↦ hC x z) (integrable_const C)
      (.of_forall fun z ↦ hk.comp (continuous_id.prodMk continuous_const))
  have h2 : Continuous fun y ↦ ∫ x', k x' y ∂P :=
    continuous_of_dominated
      (fun y ↦ (hk.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun y ↦ .of_forall fun z ↦ hC z y) (integrable_const C)
      (.of_forall fun z ↦ hk.comp (continuous_const.prodMk continuous_id))
  simp only [uncurry_def, centeredKernel_def]
  exact ((hk.sub (h1.comp continuous_fst)).sub (h2.comp continuous_snd)).add continuous_const

/-- **The centred feature map.** If `k(x, y) = ⟪φ x, φ y⟫` for an integrable `φ` with integral `m`,
then `k_P(x, y) = ⟪φ x - m, φ y - m⟫`. For instance the centred linear kernel on `ℝ` under a law
with mean `m` is `(x - m) * (y - m)`. -/
theorem centeredKernel_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : X → H} (hφ : Integrable φ P) (x y : X) :
    centeredKernel P (fun x y ↦ ⟪φ x, φ y⟫_ℝ) x y =
      ⟪φ x - ∫ z, φ z ∂P, φ y - ∫ z, φ z ∂P⟫_ℝ := by
  have h (c : H) : ∫ z, ⟪φ z, c⟫_ℝ ∂P = ⟪∫ z, φ z ∂P, c⟫_ℝ := by
    simpa only [real_inner_comm] using integral_inner hφ c
  simp only [centeredKernel_def, integral_inner hφ, h, inner_sub_left, inner_sub_right]
  ring

end TauCeti

namespace Matrix.PosSemidef

open TauCeti

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {μ P : Measure X}

/-- For a positive-definite kernel with canonical feature map `Φ` and mean embedding `m`, the
centred kernel is the inner product `k_P(x, y) = ⟪Φ x - m P, Φ y - m P⟫` of the centred features. -/
theorem centeredKernel_eq_inner (hk : Matrix.PosSemidef k)
    (hP : Integrable hk.kolmogorovFeature P) (x y : X) :
    centeredKernel P k x y = ⟪hk.kolmogorovFeature x - hk.kernelMeanEmbedding P,
      hk.kolmogorovFeature y - hk.kernelMeanEmbedding P⟫_ℝ := by
  rw [kernelMeanEmbedding_def, ← centeredKernel_inner hP]
  simp only [inner_kolmogorovFeature]

/-- The centred kernel of a positive-definite kernel is positive definite. -/
theorem centeredKernel (hk : Matrix.PosSemidef k) (hP : Integrable hk.kolmogorovFeature P) :
    Matrix.PosSemidef (TauCeti.centeredKernel P k) := by
  have h : TauCeti.centeredKernel P k =
      Matrix.gram ℝ fun x ↦ hk.kolmogorovFeature x - hk.kernelMeanEmbedding P := by
    ext x y
    rw [hk.centeredKernel_eq_inner hP, Matrix.gram_apply]
  exact h ▸ Matrix.posSemidef_gram ℝ _

/-- **The squared MMD is the double integral of the centred kernel**: for a probability measure `μ`
and a measure `P` for which the feature map is integrable,
`MMD(μ, P)² = ∫∫ k_P(x, y) dμ(x) dμ(y)`, where `k_P` is the kernel centred under `P`. -/
theorem mmd_sq_eq_integral_centeredKernel (hk : Matrix.PosSemidef k) [IsProbabilityMeasure μ]
    (hμ : Integrable hk.kolmogorovFeature μ) (hP : Integrable hk.kolmogorovFeature P) :
    hk.mmd μ P ^ 2 = ∫ y, ∫ x, TauCeti.centeredKernel P k x y ∂μ ∂μ := by
  set m := hk.kernelMeanEmbedding P
  have hint : Integrable (fun x ↦ hk.kolmogorovFeature x - m) μ := hμ.sub (integrable_const m)
  have hmean : ∫ x, hk.kolmogorovFeature x - m ∂μ = hk.kernelMeanEmbedding μ - m := by
    rw [integral_sub hμ (integrable_const m), ← kernelMeanEmbedding_def]
    simp
  have h (c : hk.KolmogorovSpace) : ∫ x, ⟪hk.kolmogorovFeature x - m, c⟫_ℝ ∂μ =
      ⟪hk.kernelMeanEmbedding μ - m, c⟫_ℝ := by
    simpa only [real_inner_comm, hmean] using integral_inner hint c
  simp only [hk.centeredKernel_eq_inner hP, h, integral_inner hint, hmean, mmd_def,
    real_inner_self_eq_norm_sq, m]

end Matrix.PosSemidef
