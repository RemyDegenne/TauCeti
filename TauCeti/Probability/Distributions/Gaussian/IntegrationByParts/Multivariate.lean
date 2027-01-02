/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Multivariate Gaussian integration by parts

If `X` is a Gaussian random vector, `L` a continuous linear functional and `f` a test function, then
`𝔼[(L X - 𝔼[L X]) • f X] = 𝔼[∂_c f X]`,
where `c` is the covariance vector of `L`: the vector with `L' c = cov[L' X, L X]` for every
continuous linear functional `L'`. The function `f` needs a derivative in the direction `c` only,
and this derivative may exist in an integrated sense: on almost every line of direction `c`, `f` is
almost everywhere an indefinite integral of `∂_c f`. These are the almost differentiable functions
of Stein, for the single direction `c`. For a differentiable `f` the derivative is `f' X c`, and in
coordinates this is the identity
`𝔼[(X k - 𝔼[X k]) • f X] = ∑ l, cov[X k, X l] • 𝔼[∂ₗ f X]`
of Anderson, Guionnet and Zeitouni, used to differentiate expectations of functions of
Gaussian matrices and, for a covariance `v • 1`, as Stein's identity in estimation theory.

The covariance may be singular. In the functional form the only integrability hypotheses are
those of the two sides. The coordinate forms for a general covariance assume integrability of the
centered side and of every partial derivative `∂ₗ f X`; the isotropic forms for `N(θ, v I)`
assume integrability of the centered side and of the `i`-th partial derivative only.
For independent Gaussian coordinates with possibly different variances, and for the isotropic forms
along a vector, differentiability along the selected direction suffices, with the same two
integrability conditions.

## Main results

* `ProbabilityTheory.HasGaussianLaw.integral_dual_sub_smul_eq_integral_of_ae_eq_add_integral`:
  integration by parts along a continuous linear functional, for a Gaussian random vector in a
  separable Banach space and a test function with values in a normed space that is an indefinite
  integral on almost every line of direction `c`.
* `ProbabilityTheory.HasGaussianLaw.integral_dual_sub_smul_eq_integral_lineDeriv`: the same
  identity for a test function with a derivative in the direction `c` at every point. Its version
  `..._of_locallyLipschitz` is for a locally Lipschitz function with values in a finite-dimensional
  space.
* `ProbabilityTheory.HasGaussianLaw.integral_dual_sub_smul_eq_integral_fderiv`: the same identity
  for a differentiable test function.
* `ProbabilityTheory.HasGaussianLaw.integral_repr_sub_smul_eq_sum_covariance_smul_integral_fderiv`:
  the coordinate form with respect to a finite basis.
* `ProbabilityTheory.HasGaussianLaw.integral_sub_smul_eq_sum_covariance_smul_integral_fderiv`:
  the coordinate form for a jointly Gaussian finite family of real random variables.
* `TauCeti.Probability.integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian`:
  the coordinate form for `multivariateGaussian m S`.
* `TauCeti.Probability.integral_apply_sub_smul_eq_smul_integral_lineDeriv_pi_gaussianReal`:
  integration by parts for `Measure.pi fun j ↦ gaussianReal (m j) (v j)`, assuming
  `LineDifferentiableAt` everywhere along `Pi.single i 1` and integrability of the
  centered product and that directional derivative.
* `TauCeti.Probability.integral_inner_sub_smul_multivariateGaussian`: integration by parts along a
  vector `w` for `X ~ N(m, v I)`, `v ≥ 0`, `E[⟪w, X - m⟫ f(X)] = v E[∂_w f(X)]`, assuming
  `LineDifferentiableAt` everywhere along `w` and that the two sides are integrable. Its version
  `..._of_hasCompactSupport` is for `f` of class `C¹` with compact support.
  `TauCeti.Probability.integral_inner_smul_stdGaussian` is the identity for the standard Gaussian
  law of a finite-dimensional inner product space.
* `TauCeti.Probability.integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian`: Stein's
  identity `E[(Xᵢ - θᵢ) f(X)] = v E[∂ᵢ f(X)]` for `X ~ N(θ, v I)`, `v ≥ 0`, and a differentiable
  real `f` such that `(xᵢ - θᵢ) f` and the partial derivative `∂ᵢ f` are integrable.
* `TauCeti.Probability.gaussian_integration_by_parts`: the same identity
  `E[(Xᵢ - θᵢ) gᵢ(X)] = v E[∂ᵢ gᵢ(X)]` for the coordinates of a differentiable `L²` vector field
  `g` whose diagonal partial derivative `∂ᵢ gᵢ` is integrable; the integrability of
  `(xᵢ - θᵢ) gᵢ(x)` is `TauCeti.Probability.integrable_sub_mul_apply_of_memLp` from
  `TauCeti.Probability.Distributions.Gaussian.Multivariate`.
* `TauCeti.Probability.integral_fderiv_sub_eq_mul_integral_laplacian_multivariateGaussian`:
  Stein's identity in Laplacian form, `E[Df(X) (X - θ)] = v E[Δf(X)]` for `X ~ N(θ, v I)`,
  the sum over the coordinates of Stein's identity applied to the partial derivatives `∂ᵢ f`.

## Implementation notes

When `L c ≠ 0`, put `T = (L X - 𝔼[L X]) / L c`. Then `X = (X - T • c) + T • c`, and `X - T • c` and
`T` are uncorrelated, hence independent since they are jointly Gaussian. Conditionally on the first
summand, the identity is the one-dimensional Gaussian integration by parts in the real variable
`T`, on a line of direction `c`, and Fubini's theorem on the product law reassembles it. When
`L c = 0` the variable `L X` is almost surely constant and `c = 0`, so both sides vanish.

The general forms state their integrability hypotheses for the law `P.map X` of `X` rather than for
the composition with `X`: they do not assume that the test function and its derivative are
measurable, which does not follow from the measurability of their compositions with `X`.

The identity for a product of real Gaussian laws is the functional form for the `i`-th coordinate,
whose covariance vector is `v i • Pi.single i 1`.

The isotropic identities are the functional form for the functional `x ↦ ⟪w, x⟫`, whose
covariance vector under `N(θ, v I)` is `v • w`. For the coordinate `x ↦ x i` this is `w = eᵢ`, and
only the derivative along `eᵢ` enters, which is why they need no integrability of the other partial
derivatives.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Lemma 2.4.5.
* C. Stein, *Estimation of the mean of a multivariate normal distribution*, Ann. Statist. 9
  (1981), Lemma 2.
* M. J. Schervish, *Theory of Statistics*, Springer, 1995, Lemmas 3.51–3.52, pp. 163–164.

The isotropic Stein identities are adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Inference/Gaussian.lean`.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/Probability/Distributions/Gaussian/IntegrationByParts.lean`, declarations
`ProbabilityTheory.IsGaussian.integral_sub_smul_eq_integral_of_ae_integral_eq_sub`,
`ProbabilityTheory.IsGaussian.integral_sub_smul_eq_integral_lineDeriv` and
`ProbabilityTheory.IsGaussian.integral_sub_mul_eq_integral_lineDeriv_of_locallyLipschitz`, and file
`LMLExplore/Probability/Distributions/Gaussian/Regression.lean`, declaration
`ProbabilityTheory.IsGaussian.exists_measurePreserving_add_smul`. Here the statements are for a
random vector with a Gaussian law, the test function agrees with an indefinite integral almost
everywhere only, and a locally Lipschitz function may take values in a finite-dimensional space.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory.HasGaussianLaw

variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Ω → E}

/-- If `L c > 0`, then the law of `X` is the law of `Y + T • c`, where `L Y` is almost surely the
mean of `L X`, and `T` is a real variable independent of `Y`, with law `N(0, (L c)⁻¹)`. -/
private theorem exists_measurePreserving_add_smul [CompleteSpace E] [SecondCountableTopology E]
    (hX : HasGaussianLaw X P) (L : StrongDual ℝ E) {c : E}
    (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P])
    (hLc : 0 < L c) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, L y = ∫ ω, L (X ω) ∂P) ∧
      MeasurePreserving (fun p : E × ℝ ↦ p.1 + p.2 • c)
        (ν.prod (gaussianReal 0 (L c).toNNReal⁻¹)) (P.map X) := by
  have := hX.isProbabilityMeasure
  have hXm := hX.aemeasurable
  have hvar : L c = Var[fun ω ↦ L (X ω); P] := by rw [← covariance_self (by fun_prop), hc]
  set a := ∫ ω, L (X ω) ∂P
  let T (ω : Ω) : ℝ := (L (X ω) - a) / L c
  let Y (ω : Ω) : E := X ω - T ω • c
  have hY : AEMeasurable Y P := by fun_prop
  have hT : HasLaw T (gaussianReal 0 (L c).toNNReal⁻¹) P := by
    have h : HasLaw (fun ω ↦ L (X ω)) (gaussianReal a (L c).toNNReal) P :=
      ⟨by fun_prop, by rw [hvar]; exact (hX.map_fun L).map_eq_gaussianReal⟩
    convert gaussianReal_div_const (gaussianReal_sub_const h a) (L c) using 2
    · simp
    · ext
      simp only [NNReal.coe_inv, NNReal.coe_div, NNReal.coe_mk, Real.coe_toNNReal _ hLc.le]
      field_simp
  have hind : IndepFun Y T P := by
    have h := (hX.indepFun_sub_smul_of_covariance L hc hLc.ne').comp
      (φ := fun x ↦ x + (a / L c) • c) (ψ := fun s ↦ (s - a) / L c) (by fun_prop) (by fun_prop)
    refine h.congr (.of_forall fun ω ↦ ?_) .rfl
    simp only [Y, T, Function.comp_apply]
    module
  refine ⟨P.map Y, (Measure.isProbabilityMeasure_map_iff hY).2 this, ?_, by fun_prop, ?_⟩
  · refine (ae_map_iff hY (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2
      (.of_forall fun ω ↦ ?_)
    simp only [Y, T, map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  · rw [← hT.map_eq, ← (indepFun_iff_map_prod_eq_prod_map_map hY hT.aemeasurable).1 hind,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk hT.aemeasurable)]
    simp [Y, Function.comp_def]

/-- If `L c = 0`, then `L X` is almost surely equal to its mean, and `c = 0`. -/
private theorem ae_eq_integral_and_eq_zero_of_apply_eq_zero (hX : HasGaussianLaw X P)
    (L : StrongDual ℝ E) {c : E}
    (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P])
    (hLc : L c = 0) : (∀ᵐ ω ∂P, L (X ω) = ∫ ω', L (X ω') ∂P) ∧ c = 0 := by
  have := hX.isProbabilityMeasure
  have hXm := hX.aemeasurable
  have hvar : Var[fun ω ↦ L (X ω); P] = 0 := by
    rw [← covariance_self (by fun_prop), ← hc, hLc]
  have hae := ae_eq_integral_of_variance_eq_zero (hX.map_fun L).memLp_two hvar
  refine ⟨hae, SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun L' ↦ ?_⟩
  rw [hc, covariance]
  refine integral_eq_zero_of_ae (hae.mono fun ω hω ↦ ?_)
  simp [hω]

/-- Translation of a function that is almost everywhere an indefinite integral. The hypothesis may
use the local integrability of the translate of `g'`. -/
private theorem ae_eq_add_integral_of_comp_add_right {g g' : ℝ → F} {C : F} {s : ℝ}
    (hg' : LocallyIntegrable g')
    (hg : LocallyIntegrable (fun r ↦ g' (r + s)) →
      ∀ᵐ t : ℝ, g (t + s) = C + ∫ r in 0..t, g' (r + s)) :
    ∀ᵐ t : ℝ, g t = C + ∫ r in s..t, g' r := by
  rw [← map_add_right_eq_self volume s] at hg'
  have h := hg ((locallyIntegrable_map_homeomorph (Homeomorph.addRight s)).1 hg')
  simpa using (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae h

/-- **Multivariate Gaussian integration by parts** for an indefinite integral. Let `X` be a Gaussian
random vector, `L` a continuous linear functional and `c` the covariance vector of `L`,
characterized by `L' c = cov[L' X, L X]` for every continuous linear functional `L'`. Suppose that
on almost every line of direction `c` the function `f` agrees almost everywhere with an indefinite
integral of `f'`. If both sides are integrable, then `𝔼[(L X - 𝔼[L X]) • f X] = 𝔼[f' X]`.

The derivative of `f` in the direction `c` has to exist in this integrated sense only, and nothing
is assumed in the other directions. Since `f'` is integrable for the law of `X`, it is locally
integrable on almost every line of direction `c`; the hypothesis `hf` may use this, and is not
needed on the other lines. The covariance of `X` may be singular. -/
theorem integral_dual_sub_smul_eq_integral_of_ae_eq_add_integral [CompleteSpace E]
    [SecondCountableTopology E] (hX : HasGaussianLaw X P) (L : StrongDual ℝ E) {c : E}
    (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P]) {f f' : E → F}
    (hf : ∀ᵐ x ∂P.map X, LocallyIntegrable (fun r : ℝ ↦ f' (x + r • c)) →
      ∀ᵐ t : ℝ, f (x + t • c) = f x + ∫ r in 0..t, f' (x + r • c))
    (hxf : Integrable (fun x ↦ (L x - ∫ ω, L (X ω) ∂P) • f x) (P.map X))
    (hdf : Integrable f' (P.map X)) :
    ∫ ω, (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω) ∂P = ∫ ω, f' (X ω) ∂P := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  rcases eq_or_ne (L c) 0 with hLc | hLc
  · obtain ⟨hae, rfl⟩ := hX.ae_eq_integral_and_eq_zero_of_apply_eq_zero L hc hLc
    -- On a line of direction `0`, the hypothesis `hf` reads `f x = f x + t • f' x`.
    refine integral_congr_ae ?_
    filter_upwards [hae, ae_of_ae_map hX.aemeasurable hf] with ω hω hfω
    simp only [smul_zero, add_zero, intervalIntegral.integral_const, sub_zero, left_eq_add,
      smul_eq_zero, locallyIntegrable_const, forall_const] at hfω
    obtain ⟨t, ht, ht0⟩ := (hfω.and (Measure.ae_ne volume (0 : ℝ))).exists
    rw [hω, sub_self, zero_smul, ht.resolve_left ht0]
  have hLc0 : 0 < L c := by
    have hXm := hX.aemeasurable
    refine lt_of_le_of_ne ?_ hLc.symm
    rw [hc, covariance_self (by fun_prop)]
    exact variance_nonneg _ _
  obtain ⟨ν, hν, hνL, hψ⟩ := hX.exists_measurePreserving_add_smul L hc hLc0
  set γ := gaussianReal 0 (L c).toNNReal⁻¹
  have hγ : (L c).toNNReal⁻¹ ≠ 0 := by simpa using hLc0
  -- Both sides are iterated integrals over the lines of direction `c`.
  have key {G : E → F} (hG : Integrable G (P.map X)) :
      ∫ ω, G (X ω) ∂P = ∫ y, ∫ t, G (y + t • c) ∂γ ∂ν := by
    have hG' := hψ.integrable_comp_of_integrable hG
    rw [← integral_map hX.aemeasurable hG.1, ← hψ.map_eq,
      integral_map hψ.aemeasurable (hψ.map_eq ▸ hG.1)]
    exact integral_prod _ hG'
  rw [key hxf, key hdf]
  refine integral_congr_ae ?_
  filter_upwards [hνL, (hψ.integrable_comp_of_integrable hdf).prod_right_ae,
    Measure.ae_ae_of_ae_prod (hψ.quasiMeasurePreserving.ae hf)] with y hyL hyi hy
  obtain ⟨s, hs⟩ := hy.exists
  have hshift (r : ℝ) : y + s • c + r • c = y + (r + s) • c := by module
  simp only [hshift] at hs
  have hline : ∀ᵐ t : ℝ, f (y + t • c) = f (y + s • c) + ∫ r in s..t, f' (y + r • c) :=
    ae_eq_add_integral_of_comp_add_right (g := fun t ↦ f (y + t • c))
      (g' := fun r ↦ f' (y + r • c)) (hyi.locallyIntegrable_of_gaussianReal hγ) hs
  have hL (t : ℝ) : (L (y + t • c) - ∫ ω, L (X ω) ∂P) • f (y + t • c) =
      L c • ((t - 0) • f (y + t • c)) := by
    rw [map_add, map_smul, hyL, smul_smul, smul_eq_mul]
    congr 1
    ring
  simp only [hL]
  rw [integral_smul,
    TauCeti.Probability.integral_sub_smul_eq_smul_integral_gaussianReal_of_ae_eq_add_integral
      hline hyi, smul_smul, NNReal.coe_inv, Real.coe_toNNReal _ hLc0.le, mul_inv_cancel₀ hLc,
    one_smul]

/-- **Multivariate Gaussian integration by parts along a line derivative.** Let `X` be a Gaussian
random vector, `L` a continuous linear functional and `c` the covariance vector of `L`. For a test
function `f` that has a derivative in the direction `c` at every point, and such that both sides are
integrable, `𝔼[(L X - 𝔼[L X]) • f X] = 𝔼[∂_c f X]`.
The covariance of `X` may be singular. -/
theorem integral_dual_sub_smul_eq_integral_lineDeriv [CompleteSpace E] [SecondCountableTopology E]
    (hX : HasGaussianLaw X P) (L : StrongDual ℝ E) {c : E}
    (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P]) {f : E → F}
    (hf : ∀ x, LineDifferentiableAt ℝ f x c)
    (hxf : Integrable (fun x ↦ (L x - ∫ ω, L (X ω) ∂P) • f x) (P.map X))
    (hdf : Integrable (fun x ↦ lineDeriv ℝ f x c) (P.map X)) :
    ∫ ω, (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω) ∂P = ∫ ω, lineDeriv ℝ f (X ω) c ∂P := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  refine hX.integral_dual_sub_smul_eq_integral_of_ae_eq_add_integral L hc
    (.of_forall fun x hx ↦ .of_forall fun t ↦ ?_) hxf hdf
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ (hf (x + r • c)).hasLineDerivAt.hasDerivAt_add_smul) (hx.intervalIntegrable 0 t)
  rw [h, zero_smul, add_zero, add_sub_cancel]

/-- **Multivariate Gaussian integration by parts for a locally Lipschitz function.** Let `X` be a
Gaussian random vector, `L` a continuous linear functional and `c` the covariance vector of `L`. For
a locally Lipschitz test function `f` with values in a finite-dimensional space, and such that both
sides are integrable, `𝔼[(L X - 𝔼[L X]) • f X] = 𝔼[∂_c f X]`.
The covariance of `X` may be singular. -/
theorem integral_dual_sub_smul_eq_integral_lineDeriv_of_locallyLipschitz [CompleteSpace E]
    [SecondCountableTopology E] [FiniteDimensional ℝ F]
    (hX : HasGaussianLaw X P) (L : StrongDual ℝ E) {c : E}
    (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P]) {f : E → F}
    (hf : LocallyLipschitz f)
    (hxf : Integrable (fun x ↦ (L x - ∫ ω, L (X ω) ∂P) • f x) (P.map X))
    (hdf : Integrable (fun x ↦ lineDeriv ℝ f x c) (P.map X)) :
    ∫ ω, (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω) ∂P = ∫ ω, lineDeriv ℝ f (X ω) c ∂P := by
  refine hX.integral_dual_sub_smul_eq_integral_of_ae_eq_add_integral L hc
    (.of_forall fun x _ ↦ .of_forall fun t ↦ ?_) hxf hdf
  have hline : ContDiff ℝ 1 fun r : ℝ ↦ x + r • c := by fun_prop
  have h := ((hf.comp hline.locallyLipschitz).absolutelyContinuousOnInterval
    0 t).integral_deriv_eq_sub_of_finiteDimensional
  simp only [Function.comp_def, TauCeti.deriv_comp_add_smul_eq_lineDeriv, zero_smul, add_zero] at h
  rw [h, add_sub_cancel]

/-- **Multivariate Gaussian integration by parts.** Let `X` be a Gaussian random vector, `L` a
continuous linear functional and `c` the covariance vector of `L`, characterized by
`L' c = cov[L' X, L X]` for every continuous linear functional `L'`. For a differentiable test
function `f` such that both sides are integrable,
`𝔼[(L X - 𝔼[L X]) • f X] = 𝔼[f' X c]`.
The covariance of `X` may be singular. -/
theorem integral_dual_sub_smul_eq_integral_fderiv [CompleteSpace E] [SecondCountableTopology E]
    (hX : HasGaussianLaw X P) (L : StrongDual ℝ E) {c : E}
    (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P])
    (f : E → F) (hf : Differentiable ℝ f)
    (hxf : Integrable (fun ω ↦ (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω)) P)
    (hdf : Integrable (fun ω ↦ fderiv ℝ f (X ω) c) P) :
    ∫ ω, (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω) ∂P = ∫ ω, fderiv ℝ f (X ω) c ∂P := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  simp only [← (hf _).lineDeriv_eq_fderiv] at hdf ⊢
  refine hX.integral_dual_sub_smul_eq_integral_lineDeriv L hc
    (fun x ↦ (hf x).lineDifferentiableAt) ?_ ?_
  · exact (integrable_map_measure ((L.continuous.sub continuous_const).smul
      hf.continuous).aestronglyMeasurable hX.aemeasurable).2 hxf
  · exact (integrable_map_measure (aestronglyMeasurable_lineDeriv hf.continuous _)
      hX.aemeasurable).2 hdf

/-- The covariance vector of the `k`-th coordinate of a Gaussian random vector `X` in a finite
basis `b` is `∑ l, cov[X l, X k] • b l`: every continuous linear functional `L'` takes it to
`cov[L' X, X k]`. -/
theorem apply_sum_covariance_smul_eq_covariance {ι : Type*} [Fintype ι]
    (hX : HasGaussianLaw X P) (b : Module.Basis ι ℝ E) (k : ι) (L' : StrongDual ℝ E) :
    L' (∑ l, cov[fun ω ↦ b.repr (X ω) l, fun ω ↦ b.repr (X ω) k; P] • b l) =
      cov[fun ω ↦ L' (X ω), fun ω ↦ b.repr (X ω) k; P] := by
  have := hX.isProbabilityMeasure
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hmem (l : ι) : MemLp (fun ω ↦ b.repr (X ω) l) 2 P :=
    (hX.map_fun (LinearMap.toContinuousLinearMap (b.coord l))).memLp_two
  have hL' : (fun ω ↦ L' (X ω)) = fun ω ↦ ∑ l, b.repr (X ω) l * L' (b l) := by
    ext ω
    conv_lhs => rw [← b.sum_repr (X ω)]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [hL', map_sum, map_smul, smul_eq_mul]
  rw [covariance_fun_sum_left (fun l ↦ (hmem l).mul_const _) (hmem k)]
  simp only [covariance_mul_const_left]

/-- **Multivariate Gaussian integration by parts in a basis.** If `X` is a Gaussian random vector
and `b` a finite basis, then for a differentiable test function `f` such that
`(X k - 𝔼[X k]) • f X` and each `∂ₗ f X` are integrable,
`𝔼[(X k - 𝔼[X k]) • f X] = ∑ l, cov[X k, X l] • 𝔼[∂ₗ f X]`,
where `X k` is the `k`-th coordinate of `X` and `∂ₗ f` the derivative of `f` in the direction of
`b l`. The covariance may be singular. -/
theorem integral_repr_sub_smul_eq_sum_covariance_smul_integral_fderiv {ι : Type*} [Fintype ι]
    (hX : HasGaussianLaw X P) (b : Module.Basis ι ℝ E) (f : E → F) (hf : Differentiable ℝ f)
    (k : ι) (hxf : Integrable (fun ω ↦ (b.repr (X ω) k - ∫ ω', b.repr (X ω') k ∂P) • f (X ω)) P)
    (hdf : ∀ l, Integrable (fun ω ↦ fderiv ℝ f (X ω) (b l)) P) :
    ∫ ω, (b.repr (X ω) k - ∫ ω', b.repr (X ω') k ∂P) • f (X ω) ∂P =
      ∑ l, cov[fun ω ↦ b.repr (X ω) k, fun ω ↦ b.repr (X ω) l; P] •
        ∫ ω, fderiv ℝ f (X ω) (b l) ∂P := by
  have := hX.isProbabilityMeasure
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : SecondCountableTopology E := inferInstance
  let C (l : ι) : StrongDual ℝ E := LinearMap.toContinuousLinearMap (b.coord l)
  have hC (l : ι) (x : E) : C l x = b.repr x l := by simp [C]
  set c : E := ∑ l, cov[fun ω ↦ b.repr (X ω) l, fun ω ↦ b.repr (X ω) k; P] • b l
  have hc (L' : StrongDual ℝ E) :
      L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ C k (X ω); P] := by
    simpa only [hC] using hX.apply_sum_covariance_smul_eq_covariance b k L'
  have hdc : Integrable (fun ω ↦ fderiv ℝ f (X ω) c) P := by
    simp only [c, map_sum, map_smul]
    exact integrable_finsetSum _ fun l _ ↦ (hdf l).smul _
  have h := integral_dual_sub_smul_eq_integral_fderiv hX (C k) hc f hf hxf hdc
  simp only [hC] at h
  rw [h]
  simp only [c, map_sum, map_smul]
  rw [integral_finsetSum]
  · simp [integral_smul, covariance_comm]
  · exact fun l _ ↦ (hdf l).smul _

/-- **Multivariate Gaussian integration by parts in coordinates.** If the finite family of real
random variables `X ω k` is jointly Gaussian, then for a differentiable test function `f` such
that `(X k - 𝔼[X k]) • f X` and each `∂ₗ f X` are integrable,
`𝔼[(X k - 𝔼[X k]) • f X] = ∑ l, cov[X k, X l] • 𝔼[∂ₗ f X]`.
The covariance may be singular. -/
theorem integral_sub_smul_eq_sum_covariance_smul_integral_fderiv {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) (f : (ι → ℝ) → F)
    (hf : Differentiable ℝ f) (k : ι)
    (hxf : Integrable (fun ω ↦ (X ω k - ∫ ω', X ω' k ∂P) • f (X ω)) P)
    (hdf : ∀ l, Integrable (fun ω ↦ fderiv ℝ f (X ω) (Pi.single l 1)) P) :
    ∫ ω, (X ω k - ∫ ω', X ω' k ∂P) • f (X ω) ∂P =
      ∑ l, cov[fun ω ↦ X ω k, fun ω ↦ X ω l; P] •
        ∫ ω, fderiv ℝ f (X ω) (Pi.single l 1) ∂P := by
  simpa using hX.integral_repr_sub_smul_eq_sum_covariance_smul_integral_fderiv
    (Pi.basisFun ℝ ι) f hf k (by simpa using hxf) (by simpa using hdf)

end ProbabilityTheory.HasGaussianLaw

namespace TauCeti.Probability

/-- Gaussian integration by parts in one coordinate of a product of real Gaussian laws.
The test function only needs to be differentiable along that coordinate, with integrable
partial derivative and integrable centered product. -/
theorem integral_apply_sub_smul_eq_smul_integral_lineDeriv_pi_gaussianReal {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ι → ℝ) (v : ι → ℝ≥0) {f : (ι → ℝ) → E} (i : ι)
    (hf : ∀ x, LineDifferentiableAt ℝ f x (Pi.single i 1))
    (hxf : Integrable (fun x ↦ (x i - m i) • f x) (Measure.pi fun j ↦ gaussianReal (m j) (v j)))
    (hdf : Integrable (fun x ↦ lineDeriv ℝ f x (Pi.single i 1))
      (Measure.pi fun j ↦ gaussianReal (m j) (v j))) :
    (∫ x, (x i - m i) • f x ∂(Measure.pi fun j ↦ gaussianReal (m j) (v j))) =
      (v i : ℝ) • ∫ x, lineDeriv ℝ f x (Pi.single i 1)
        ∂(Measure.pi fun j ↦ gaussianReal (m j) (v j)) := by
  let μ j := gaussianReal (m j) (v j)
  have hX : HasGaussianLaw id (Measure.pi μ) := IsGaussian.hasGaussianLaw_id
  have hmean : ∫ x, x i ∂Measure.pi μ = m i := by
    simpa [μ] using integral_comp_eval (μ := μ) (i := i) aestronglyMeasurable_id
  have hcov (l : ι) : cov[fun x ↦ x l, fun x ↦ x i; Measure.pi μ] =
      if l = i then (v i : ℝ) else 0 := by
    have hmem (j : ι) : MemLp (fun x : ι → ℝ ↦ x j) 2 (Measure.pi μ) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval μ j)
    split_ifs with h
    · rw [h, covariance_self (hmem i).aemeasurable]
      simpa [μ] using (measurePreserving_eval μ i).variance_fun_comp (f := id) aemeasurable_id
    · exact ((iIndepFun_pi (μ := μ) fun _ ↦ aemeasurable_id).indepFun h).covariance_eq_zero
        (hmem l) (hmem i)
  -- The covariance vector of the `i`-th coordinate is `v i • Pi.single i 1`.
  have hc (L : StrongDual ℝ (ι → ℝ)) : L ((v i : ℝ) • Pi.single i 1) =
      cov[fun x ↦ L (id x), fun x ↦ ContinuousLinearMap.proj (R := ℝ) i (id x); Measure.pi μ] := by
    simpa [hcov] using hX.apply_sum_covariance_smul_eq_covariance (Pi.basisFun ℝ ι) i L
  have h := hX.integral_dual_sub_smul_eq_integral_lineDeriv (.proj i) hc (fun x ↦ (hf x).smul _)
    (by simpa [hmean] using hxf) (by simpa [lineDeriv_smul] using hdf.fun_smul (v i : ℝ))
  simpa [hmean, lineDeriv_smul, integral_smul] using h

/-- **Gaussian integration by parts for a multivariate Gaussian.** For a positive-semidefinite
covariance matrix `S` and a differentiable test function `f` such that `(x i - m i) • f x` and
every partial derivative `∂ⱼ f` are integrable under `N(m, S)`,
`∫ (x i - m i) • f x ∂N(m, S) = ∑ j, S i j • ∫ ∂ⱼ f x ∂N(m, S)`.
Under these hypotheses, for `S = v • 1` this gives Stein's identity
`𝔼[(X i - m i) • f X] = v • 𝔼[∂ᵢ f X]`. -/
theorem integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (f : EuclideanSpace ℝ ι → F) (hf : Differentiable ℝ f) (i : ι)
    (hxf : Integrable (fun x ↦ (x i - m i) • f x) (multivariateGaussian m S))
    (hdf : ∀ j, Integrable (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1))
      (multivariateGaussian m S)) :
    ∫ x, (x i - m i) • f x ∂multivariateGaussian m S =
      ∑ j, S i j • ∫ x, fderiv ℝ f x (EuclideanSpace.single j 1) ∂multivariateGaussian m S := by
  have hX := IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian m S)
  have h := hX.integral_repr_sub_smul_eq_sum_covariance_smul_integral_fderiv
    (EuclideanSpace.basisFun ι ℝ).toBasis f hf i (by simpa using hxf) (by simpa using hdf)
  simpa [covariance_eval_multivariateGaussian hS] using h

open scoped RealInnerProductSpace in
/-- **Gaussian integration by parts along a direction.** For a standard Gaussian vector `X`, a
vector `v` and a function `F` that has a derivative in the direction `v` at every point, and such
that both sides are integrable, `E[⟪v, X⟫ F(X)] = E[∂ᵥ F(X)]`. -/
theorem integral_inner_smul_stdGaussian {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (v : E) {F : E → V}
    (hF : ∀ x, LineDifferentiableAt ℝ F x v)
    (h₁ : Integrable (fun x ↦ ⟪v, x⟫ • F x) (stdGaussian E))
    (h₂ : Integrable (fun x ↦ lineDeriv ℝ F x v) (stdGaussian E)) :
    ∫ x, ⟪v, x⟫ • F x ∂stdGaussian E = ∫ x, lineDeriv ℝ F x v ∂stdGaussian E := by
  have hc (L : StrongDual ℝ E) : L v =
      cov[fun x ↦ L (id x), fun x ↦ innerSL ℝ v (id x); stdGaussian E] := by
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective L
    simp [InnerProductSpace.toDual_apply_apply]
  have h := IsGaussian.hasGaussianLaw_id.integral_dual_sub_smul_eq_integral_lineDeriv
    (innerSL ℝ v) hc hF (by simpa using h₁) (by simpa using h₂)
  simpa using h

section Isotropic

open _root_.Real InnerProductSpace Laplacian
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gaussian integration by parts along a vector** under `N(m, v I)`, `v ≥ 0`: for a
function `f` that has a derivative `∂_w f` in the direction `w` at every point, and such that
`⟪w, x - m⟫ • f x` and `∂_w f x` are integrable, `E[⟪w, X - m⟫ f(X)] = v E[∂_w f(X)]`. -/
theorem integral_inner_sub_smul_multivariateGaussian {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : ℝ} (hv : 0 ≤ v) {m : EuclideanSpace ℝ ι} (w : EuclideanSpace ℝ ι)
    {f : EuclideanSpace ℝ ι → F} (hf : ∀ x, LineDifferentiableAt ℝ f x w)
    (h₁ : Integrable (fun x ↦ ⟪w, x - m⟫ • f x)
      (multivariateGaussian m (v • (1 : Matrix ι ι ℝ))))
    (h₂ : Integrable (fun x ↦ lineDeriv ℝ f x w)
      (multivariateGaussian m (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, ⟪w, x - m⟫ • f x ∂multivariateGaussian m (v • (1 : Matrix ι ι ℝ)) =
      v • ∫ x, lineDeriv ℝ f x w ∂multivariateGaussian m (v • (1 : Matrix ι ι ℝ)) := by
  set P := multivariateGaussian m (v • (1 : Matrix ι ι ℝ))
  have hS : (v • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hv
  have hmean : ∫ x, ⟪w, x⟫ ∂P = ⟪w, m⟫ := by
    simpa only [id, P, integral_id_multivariateGaussian] using
      integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := P)) w
  -- The covariance vector of the functional `x ↦ ⟪w, x⟫` is `v • w`.
  have hc (L : StrongDual ℝ (EuclideanSpace ℝ ι)) :
      L (v • w) = cov[fun x ↦ L (id x), fun x ↦ innerSL ℝ w (id x); P] := by
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).surjective L
    simp only [id, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    simp [Matrix.smul_mulVec, PiLp.inner_apply, dotProduct, mul_comm]
  have h := IsGaussian.hasGaussianLaw_id.integral_dual_sub_smul_eq_integral_lineDeriv
    (innerSL ℝ w) hc (fun x ↦ (hf x).smul v) (by simpa [hmean, inner_sub_right] using h₁)
    (by simpa [lineDeriv_smul] using h₂.fun_smul v)
  simpa [hmean, inner_sub_right, lineDeriv_smul, integral_smul] using h

/-- **Gaussian integration by parts along a vector** under `N(m, v I)`, `v ≥ 0`, for a function `f`
of class `C¹` with compact support: `E[⟪w, X - m⟫ f(X)] = v E[Df(X) w]`. -/
theorem integral_inner_sub_smul_multivariateGaussian_of_hasCompactSupport {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℝ} (hv : 0 ≤ v) (m w : EuclideanSpace ℝ ι)
    {f : EuclideanSpace ℝ ι → F} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ x, ⟪w, x - m⟫ • f x ∂multivariateGaussian m (v • (1 : Matrix ι ι ℝ)) =
      v • ∫ x, fderiv ℝ f x w ∂multivariateGaussian m (v • (1 : Matrix ι ι ℝ)) := by
  have hd := hf.differentiable one_ne_zero
  have h₂ : Integrable (fun x ↦ fderiv ℝ f x w) (multivariateGaussian m (v • 1)) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hfc.fderiv ℝ).mono fun x hx h ↦ hx (by simp [h]))
  simp only [← (hd _).lineDeriv_eq_fderiv] at h₂ ⊢
  exact integral_inner_sub_smul_multivariateGaussian hv w (fun x ↦ (hd x).lineDifferentiableAt)
    ((((innerSL ℝ w).continuous.comp (continuous_id.sub continuous_const)).smul
      hf.continuous).integrable_of_hasCompactSupport hfc.smul_left) h₂

/-- **Stein's identity** for a real function under `N(θ, v I)`, `v ≥ 0`: for a differentiable `f`
such that `(xᵢ - θᵢ) f` and the partial derivative `∂ᵢ f` are integrable,
`E[(Xᵢ - θᵢ) f(X)] = v E[∂ᵢ f(X)]`. -/
theorem integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian {v : ℝ} (hv : 0 ≤ v)
    {θ : EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) (i : ι)
    (hxf : Integrable (fun x ↦ (x i - θ i) * f x)
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))))
    (hdf : Integrable (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1))
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, (x i - θ i) * f x ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) =
      v * ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1)
        ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
  simp only [← (hf _).lineDeriv_eq_fderiv] at hdf ⊢
  simpa [EuclideanSpace.inner_single_left] using
    integral_inner_sub_smul_multivariateGaussian hv (EuclideanSpace.single i 1)
      (fun x ↦ (hf x).lineDifferentiableAt)
      (by simpa [EuclideanSpace.inner_single_left] using hxf) hdf

/-- **Stein's identity** for `X ~ N(θ, v I)`, `v ≥ 0`, and a differentiable vector field
`g ∈ L²` whose `i`-th diagonal partial derivative `∂ᵢ gᵢ` is integrable:
`E[(Xᵢ - θᵢ) gᵢ(X)] = v E[∂ᵢ gᵢ(X)]`. -/
theorem gaussian_integration_by_parts {v : ℝ} (hv : 0 ≤ v) {θ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Differentiable ℝ g)
    (hg2 : MemLp g 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) (i : ι)
    (hdi : Integrable (fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1) i)
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, (x i - θ i) * g x i ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) =
      v * ∫ x, fderiv ℝ g x (EuclideanSpace.single i 1) i
        ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
  have hd (x : EuclideanSpace ℝ ι) : fderiv ℝ (fun y ↦ g y i) x (EuclideanSpace.single i 1) =
      fderiv ℝ g x (EuclideanSpace.single i 1) i := by
    have h := (PiLp.hasFDerivAt_apply 2 (g x) i).comp x (hg x).hasFDerivAt
    rw [Function.comp_def] at h
    rw [h.fderiv, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  simp_rw [← hd] at hdi ⊢
  exact integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian hv
    ((differentiable_piLp 2).1 hg i) i
    (integrable_sub_mul_apply_of_memLp hg2 θ i) hdi

/-- **Stein's identity in Laplacian form** for `X ~ N(θ, v I)`, `v ≥ 0`: for a function `f` with
differentiable derivative such that `‖x - θ‖ ‖Df(x)‖` and `‖D²f(x)‖` are integrable,
`E[Df(X) (X - θ)] = v E[Δf(X)]`. -/
theorem integral_fderiv_sub_eq_mul_integral_laplacian_multivariateGaussian {v : ℝ} (hv : 0 ≤ v)
    {θ : EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ} (hf' : Differentiable ℝ (fderiv ℝ f))
    (hxf : Integrable (fun x ↦ ‖x - θ‖ * ‖fderiv ℝ f x‖)
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))))
    (hdf : Integrable (fun x ↦ ‖iteratedFDeriv ℝ 2 f x‖)
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, fderiv ℝ f x (x - θ) ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) =
      v * ∫ x, Δ f x ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
  set P := multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))
  set b := EuclideanSpace.basisFun ι ℝ
  have hb (i : ι) : b i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply ι ℝ i
  -- The partial derivatives `∂ᵢ f` and their derivatives along `eᵢ`, which sum to `Δ f`.
  have hdi (i : ι) : Differentiable ℝ (fun x ↦ fderiv ℝ f x (b i)) :=
    fun x ↦ (hf' x).clm_apply (differentiableAt_const _)
  have hd2 (i : ι) (x : EuclideanSpace ℝ ι) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) = iteratedFDeriv ℝ 2 f x ![b i, b i] := by
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply (hf' x) (differentiableAt_const _)]
    simp
  have hA (i : ι) : Integrable (fun x ↦ (x i - θ i) * fderiv ℝ f x (b i)) P := by
    refine hxf.mono' (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _) |>.sub
      continuous_const).mul (hdi i).continuous).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    gcongr
    · simpa using PiLp.norm_apply_le (x - θ) i
    · exact ((fderiv ℝ f x).le_opNorm _).trans (by simp)
  have hB (i : ι) : Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) P := by
    refine hdf.mono' (measurable_fderiv_apply_const ℝ _ (b i)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [hd2]
    exact ((iteratedFDeriv ℝ 2 f x).le_opNorm _).trans (by simp [Fin.prod_univ_two])
  have hlhs (x : EuclideanSpace ℝ ι) :
      fderiv ℝ f x (x - θ) = ∑ i, (x i - θ i) * fderiv ℝ f x (b i) := by
    conv_lhs => rw [← b.sum_repr (x - θ)]
    simp [b]
  simp_rw [hlhs, laplacian_eq_sum_fderiv_fderiv_apply b (hf' _)]
  rw [integral_finsetSum _ fun i _ ↦ hA i, integral_finsetSum _ fun i _ ↦ hB i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian hv (hdi i) i (hA i)
    (by simpa only [hb] using hB i)
  simpa only [hb] using h

end Isotropic

end TauCeti.Probability
