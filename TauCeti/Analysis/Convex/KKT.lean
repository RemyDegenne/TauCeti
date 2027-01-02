/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.NormalCone.Basic
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
import TauCeti.Analysis.Convex.Subdifferential.Sum.InnerProduct

/-!
# The Karush–Kuhn–Tucker conditions

Let `E` and `F` be real Hilbert spaces, `f : E → ℝ` an objective, `g : ι → E → ℝ` finitely many
inequality constraints and `A x = b` a continuous linear equality constraint, with feasible set
`{x | (∀ i, g i x ≤ 0) ∧ A x = b}`. The *Karush–Kuhn–Tucker conditions* at a point `xs` are primal
feasibility (`xs` lies in the feasible set), multipliers `l i ≥ 0` and `y : F` with complementary
slackness `l i * g i xs = 0`, and subgradients `u ∈ ∂f(xs)`, `v i ∈ ∂gᵢ(xs)` (the subdifferential
`TauCeti.subdifferential` for the inner product pairing) such that
`u + ∑ i, l i • v i + Aᵀ y = 0`, where `Aᵀ` is the Hilbert adjoint.

**Sufficiency.** The theorem `ContinuousLinearMap.isMinOn_of_kkt` assumes these conditions with
primal feasibility weakened to the equality constraint `A xs = b`, and concludes
`IsMinOn f {x | (∀ i, g i x ≤ 0) ∧ A x = b} xs`, that is, `f xs ≤ f x` for every feasible `x`.
`IsMinOn` does not include membership of `xs` in the set: without `g i xs ≤ 0` the point `xs` may
be infeasible, and the conclusion is only this comparison of objective values. When also
`g i xs ≤ 0` for all `i`, so that all the KKT conditions hold, `xs` is a minimizer of `f` on the
feasible set. No constraint qualification and no convexity hypothesis is needed: the subgradient
inequalities themselves carry the argument, and complementary slackness controls the terms with
`l i ≠ 0`.

**Lagrange multipliers.** Let `f` and the `g i` be convex on a set `C`, and let Slater's condition
hold: some point of `C` has `g i x < 0` for all `i`. If `m ≤ f x` at every `x ∈ C` with `g i x ≤ 0`
for all `i`, then `m ≤ f x + ∑ i, l i * g i x` at every `x ∈ C`, for some multipliers `l i ≥ 0`
(`ConvexOn.exists_nonneg_forall_le_add_sum_mul_of_slater`). No minimizer is needed: under the
constraint `-x ≤ 0` on `ℝ`, the function `exp (-x)` has the lower bound `0` and no minimizer. The
multipliers come from the theorem of the alternative
`Convex.exists_nonneg_weights_of_forall_exists_nonneg`, applied in `Option ι → ℝ` to the vectors
dominating `f x - m` and the constraint values at points of `C`; Slater's point makes the objective
weight positive. For a feasible minimizer `xs` and `m = f xs`, the inequality at `x = xs` gives
complementary slackness (`TauCeti.exists_lagrange_multipliers_of_slater`).

**Necessity.** Conversely, when `E` is finite-dimensional, `f` and the `g i` are convex and
Slater's condition holds (some `x` has `A x = b` and `g i x < 0` for all `i`), every feasible
minimizer satisfies the KKT conditions (`ContinuousLinearMap.exists_kkt_of_slater`). With the
multipliers of the previous paragraph for the affine fiber `C = {x | A x = b}`, `xs` minimizes the
Lagrangian `f + ∑ i, l i * g i` on the fiber, so some `-(Aᵀ y)` is a subgradient of the Lagrangian
(`ContinuousLinearMap.exists_neg_adjoint_mem_subdifferential_of_isMinOn`: by the first-order
condition `TauCeti.zero_mem_subdifferential_add_normalCone_of_isMinOn` a normal vector of the
fiber cancels a subgradient, and the normal vectors of the fiber are orthogonal to `ker A`, hence
lie in `(ker A)ᗮ = range Aᵀ`), and the
sum rule for convex functions on a finite-dimensional space splits it into subgradients of `f`
and of the `l i * g i`.

## Main statements

* `ContinuousLinearMap.isMinOn_of_kkt` — **sufficiency of the Karush–Kuhn–Tucker conditions**:
  `f xs ≤ f x` for every feasible `x`.
* `ConvexOn.exists_nonneg_forall_le_add_sum_mul_of_slater` — **Lagrange multipliers for a lower
  bound**: for convex `f`, `g i` on a set `C` with a strictly feasible point, a lower bound of `f`
  on `{x ∈ C | ∀ i, g i x ≤ 0}` is a lower bound of `f + ∑ i, l i * g i` on `C` for some `l i ≥ 0`.
* `TauCeti.exists_lagrange_multipliers_of_slater` — **Lagrange multipliers under Slater's
  condition**: for convex `f`, `g i` on a set `C` with a strictly feasible point, a minimizer of
  `f` on `{x ∈ C | ∀ i, g i x ≤ 0}` minimizes `f + ∑ i, l i * g i` on `C` for some `l i ≥ 0`
  with `l i * g i xs = 0`.
* `ContinuousLinearMap.exists_neg_adjoint_mem_subdifferential_of_isMinOn` — **optimality on an
  affine fiber**: a minimizer `xs` of a convex `L` on `{x | A x = A xs}` has `-(Aᵀ y) ∈ ∂L(xs)`.
* `ContinuousLinearMap.exists_kkt_of_slater` — **necessity of the Karush–Kuhn–Tucker conditions
  under Slater's condition**, on a finite-dimensional space.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms I*,
  Grundlehren 305, Springer 1993, Chapter VII, Theorem 2.2.5, p. 310 (for convex data).
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed.,
  Springer, 2006, Theorem 3.2.8, p. 44.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §5.5.3,
  pp. 243–244 (for differentiable data).
* D. G. Luenberger, *Optimization by Vector Space Methods*, Wiley, 1969, §8.3, Theorem 1 (for the
  multipliers of a lower bound and of a minimizer on a convex set).

The argument for sufficiency follows `CKMA.HasConvexKKTMultipliers.isMinOn`, and the argument for
necessity follows `CKMA.exists_convexKKTMultipliers`, in `CKMA/Analysis/Convex/Duality/KKT.lean`
of B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>), which are stated for the
evaluation pairing with values in `Fin m → ℝ`; here they are restated for the inner product
pairing, a general equality constraint `A : E →L[ℝ] F` and the Hilbert adjoint.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/Analysis/Convex/LagrangeDuality.lean`, declarations
`LMLExplore.exists_forall_le_add_sum_mul_of_slater`,
`LMLExplore.exists_forall_le_add_sum_mul_of_convexLike` and
`IsMinOn.exists_mul_eq_zero_and_isMinOn_add_sum_mul_of_slater`, for
`ConvexOn.exists_nonneg_forall_le_add_sum_mul_of_slater` and the derivation of
`TauCeti.exists_lagrange_multipliers_of_slater` from it. Here the weights come from
`Convex.exists_nonneg_weights_of_forall_exists_nonneg` and the multipliers are real numbers
`l i ≥ 0` instead of elements of `ℝ≥0`.
-/

public section

open Set
open scoped InnerProductSpace RealInnerProductSpace Pointwise

namespace TauCeti

/-- **Lagrange multipliers for a lower bound, under Slater's condition.** Let `f` and `g i`
(finitely many) be real functions convex on a set `C`, and let some point of `C` satisfy `g i x < 0`
for every `i`. If `m ≤ f x` for every `x ∈ C` with `g i x ≤ 0` for all `i`, then there are
multipliers `l i ≥ 0` such that `m ≤ f x + ∑ i, l i * g i x` for every `x ∈ C`. No minimizer of `f`
is assumed to exist; for a minimizer, see `TauCeti.exists_lagrange_multipliers_of_slater`. -/
theorem _root_.ConvexOn.exists_nonneg_forall_le_add_sum_mul_of_slater {E ι : Type*}
    [AddCommMonoid E] [SMul ℝ E] [Fintype ι] {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    (hf : ConvexOn ℝ C f) (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ x ∈ C, ∀ i, g i x < 0)
    {m : ℝ} (hm : ∀ x ∈ C, (∀ i, g i x ≤ 0) → m ≤ f x) :
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ ∀ x ∈ C, m ≤ f x + ∑ i, l i * g i x := by
  obtain ⟨x₀, hx₀, hx₀g⟩ := hslater
  -- the vectors dominating the objective excess over `m` (`none`) and the constraint values
  -- (`some i`) at a point of `C` form a convex set with no vector of negative coordinates
  let h (j : Option ι) (x : E) : ℝ := j.elim (f x - m) fun i => g i x
  have hh : ∀ j, ConvexOn ℝ C (h j)
    | none => by
      simpa only [h, Option.elim_none, sub_eq_add_neg, Pi.add_def] using hf.add_const (-m)
    | some i => hg i
  have hS : Convex ℝ {p : Option ι → ℝ | ∃ x ∈ C, ∀ j, h j x ≤ p j} := by
    rintro p ⟨x, hx, hxp⟩ q ⟨y, hy, hyq⟩ a b ha hb hab
    exact ⟨a • x + b • y, hf.1 hx hy ha hb hab, fun j => ((hh j).2 hx hy ha hb hab).trans <|
      add_le_add (smul_le_smul_of_nonneg_left (hxp j) ha) (smul_le_smul_of_nonneg_left (hyq j) hb)⟩
  obtain ⟨w, hw, hσ, hwS⟩ := hS.exists_nonneg_weights_of_forall_exists_nonneg
    ⟨_, x₀, hx₀, fun _ => le_rfl⟩ <| by
      rintro p ⟨x, hx, hxp⟩
      by_contra! hp
      exact ((hxp none).trans_lt (hp none)).not_ge
        (sub_nonneg.2 (hm x hx fun i => (hxp (some i)).trans (hp (some i)).le))
  have hwC (x : E) (hx : x ∈ C) : 0 ≤ w none * (f x - m) + ∑ i, w (some i) * g i x := by
    simpa only [Fintype.sum_option, h, Option.elim_none, Option.elim_some]
      using hwS _ ⟨x, hx, fun _ => le_rfl⟩
  -- Slater's point forces a positive weight on the objective
  have hwn : 0 < w none := by
    refine (hw none).lt_of_ne' fun h0 => hσ.ne' ?_
    have hle : (fun i => w (some i) * g i x₀) ≤ 0 := fun i =>
      mul_nonpos_of_nonneg_of_nonpos (hw _) (hx₀g i).le
    have hzero := (Fintype.sum_eq_zero_iff_of_nonpos hle).1
      ((Fintype.sum_nonpos hle).antisymm (by simpa [h0] using hwC x₀ hx₀))
    simp [Fintype.sum_option, h0,
      fun i => (mul_eq_zero.1 (congrFun hzero i)).resolve_right (hx₀g i).ne]
  -- normalize the objective weight to `1`
  refine ⟨fun i => w (some i) / w none, fun i => div_nonneg (hw _) hwn.le, fun x hx => ?_⟩
  have hdiv := div_nonneg (hwC x hx) hwn.le
  rw [add_div, mul_div_cancel_left₀ _ hwn.ne', Finset.sum_div] at hdiv
  simp only [div_mul_eq_mul_div]
  linarith

/-- **Lagrange multipliers under Slater's condition.** Let `f` and `g i` (finitely many) be real
functions convex on a set `C`, and let some point of `C` satisfy `g i x < 0` for every `i`. If
`xs ∈ C` satisfies `g i xs ≤ 0` and minimizes `f` on `{x | x ∈ C ∧ ∀ i, g i x ≤ 0}`, then there are
multipliers `l i ≥ 0` with complementary slackness `l i * g i xs = 0` such that `xs` minimizes the
Lagrangian `f + ∑ i, l i * g i` on all of `C`. -/
theorem exists_lagrange_multipliers_of_slater {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    [Fintype ι] {C : Set E} {f : E → ℝ} {g : ι → E → ℝ} (hf : ConvexOn ℝ C f)
    (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ x ∈ C, ∀ i, g i x < 0) {xs : E} (hxs : xs ∈ C)
    (hxsg : ∀ i, g i xs ≤ 0) (hmin : IsMinOn f {x | x ∈ C ∧ ∀ i, g i x ≤ 0} xs) :
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∀ i, l i * g i xs = 0) ∧
      ∀ x ∈ C, f xs ≤ f x + ∑ i, l i * g i x := by
  obtain ⟨l, hl, hlag⟩ := hf.exists_nonneg_forall_le_add_sum_mul_of_slater hg hslater
    fun x hx hxg => isMinOn_iff.1 hmin x ⟨hx, hxg⟩
  -- at `xs` the sum of the nonpositive terms `l i * g i xs` is nonnegative
  have hle : (fun i => l i * g i xs) ≤ 0 := fun i =>
    mul_nonpos_of_nonneg_of_nonpos (hl i) (hxsg i)
  exact ⟨l, hl, congrFun <| (Fintype.sum_eq_zero_iff_of_nonpos hle).1 <|
    (Fintype.sum_nonpos hle).antisymm ((le_add_iff_nonneg_right _).1 (hlag xs hxs)), hlag⟩

end TauCeti

namespace ContinuousLinearMap

open TauCeti InnerProductSpace

section Sufficiency

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Sufficiency of the Karush–Kuhn–Tucker conditions.** Let `xs` satisfy the equality
constraint `A xs = b`, and let `l i ≥ 0` and `y` be multipliers with complementary slackness
`l i * g i xs = 0` and subgradients `u ∈ ∂f(xs)`, `v i ∈ ∂gᵢ(xs)` for the inner product pairing
with `u + ∑ i, l i • v i + Aᵀ y = 0`. Then `f xs ≤ f x` for every `x` in the feasible set
`{x | (∀ i, g i x ≤ 0) ∧ A x = b}`. The point `xs` itself need not satisfy `g i xs ≤ 0`; when it
does, all the KKT conditions hold and `xs` is a minimizer of `f` on the feasible set. No convexity
of `f` or `g i` and no constraint qualification is assumed. -/
theorem isMinOn_of_kkt {ι : Type*} [Fintype ι] {f : E → ℝ} {g : ι → E → ℝ}
    (A : E →L[ℝ] F) (b : F) {xs : E} (hxs : A xs = b) (l : ι → ℝ) (y : F)
    (hl : ∀ i, 0 ≤ l i) (hcs : ∀ i, l i * g i xs = 0) (u : E)
    (hu : u ∈ subdifferential (innerₗ E) (fun x => (f x : EReal)) xs) (v : ι → E)
    (hv : ∀ i, v i ∈ subdifferential (innerₗ E) (fun x => (g i x : EReal)) xs)
    (hsum : u + ∑ i, l i • v i + ContinuousLinearMap.adjoint A y = 0) :
    IsMinOn f {x | (∀ i, g i x ≤ 0) ∧ A x = b} xs := by
  refine isMinOn_iff.2 fun x ⟨hgx, hAx⟩ => ?_
  have hfx := (mem_subdifferential_coe_iff _ f).1 hu x
  simp only [innerₗ_apply_apply] at hfx
  -- Each weighted constraint term `l i * ⟪x - xs, v i⟫` is at most `l i * g i x ≤ 0`.
  have hterm (i : ι) : l i * ⟪x - xs, v i⟫ ≤ 0 := by
    have hgi := (mem_subdifferential_coe_iff _ (g i)).1 (hv i) x
    simp only [innerₗ_apply_apply] at hgi
    nlinarith [mul_le_mul_of_nonneg_left hgi (hl i), mul_nonpos_of_nonneg_of_nonpos (hl i) (hgx i),
      hcs i]
  -- Pairing the stationarity condition with `x - xs`: the adjoint term vanishes on `ker A`.
  have hstat : ⟪x - xs, u⟫ + ∑ i, l i * ⟪x - xs, v i⟫ = 0 := by
    have h := congrArg (fun w => ⟪x - xs, w⟫) hsum
    simpa only [inner_add_right, inner_sum, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, map_sub, hAx, hxs, sub_self, inner_zero_left,
      inner_zero_right, add_zero] using h
  have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hterm i
  linarith

end Sufficiency

section Necessity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Optimality on an affine fiber.** On a finite-dimensional real inner product space, if `xs`
minimizes a real function `L`, convex on `E`, on the fiber `{x | A x = A xs}` of a continuous
linear map `A` through `xs`, then `-(Aᵀ y)` is a subgradient of `L` at `xs` for the inner product
pairing for some `y : F`, where `Aᵀ` is the Hilbert adjoint. -/
theorem exists_neg_adjoint_mem_subdifferential_of_isMinOn (A : E →L[ℝ] F) {L : E → ℝ}
    (hL : ConvexOn ℝ univ L) {xs : E} (hmin : IsMinOn L {x | A x = A xs} xs) :
    ∃ y : F, -adjoint A y ∈ subdifferential (innerₗ E) (fun x => (L x : EReal)) xs := by
  have hxs : xs ∈ {x | A x = A xs} := rfl
  -- the fiber `A ⁻¹' {A xs}` is convex
  have hC : Convex ℝ {x | A x = A xs} := (convex_singleton (A xs)).linear_preimage A.toLinearMap
  -- first-order condition: a subgradient of `L` for the evaluation pairing and a normal vector
  -- of the fiber add to `0`
  obtain ⟨g, hg, n, hn, hgn⟩ := zero_mem_subdifferential_add_normalCone_of_isMinOn hL hC hxs
    hL.locallyLipschitz.continuous.continuousAt hxs hmin
  rw [subdifferential_topDualPairing_flip_eq_image_toDual] at hg
  obtain ⟨w, hw, rfl⟩ := hg
  have hnw : n = -toDual ℝ E w := eq_neg_of_add_eq_zero_right hgn
  -- `n = -⟪w, ·⟫` is nonpositive on `ker A`, so `w` is orthogonal to `ker A`: `w ∈ range Aᵀ`
  have hle (e : E) (he : A e = 0) : 0 ≤ ⟪w, e⟫ := by
    have h := mem_normalCone_iff.1 hn (xs + e) (by simp [he])
    simpa [hnw] using h
  have hker : w ∈ (A : E →ₗ[ℝ] F).kerᗮ := (Submodule.mem_orthogonal' _ _).2 fun d hd =>
    le_antisymm (by simpa using hle (-d) (by simpa using hd)) (hle d hd)
  rw [A.orthogonal_ker, (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]
    at hker
  obtain ⟨y, hy⟩ := hker
  rw [ContinuousLinearMap.coe_coe] at hy
  exact ⟨-y, by rwa [map_neg, neg_neg, hy]⟩

/-- **Necessity of the Karush–Kuhn–Tucker conditions under Slater's condition.** Let `E` be a
finite-dimensional real inner product space, `f` and `g i` real functions convex on `E`, and
`A x = b` a continuous linear equality constraint. If some point `x` satisfies `A x = b` and
`g i x < 0` for every `i`, then every minimizer `xs` of `f` on the feasible set
`{x | (∀ i, g i x ≤ 0) ∧ A x = b}` carries multipliers `l i ≥ 0` and `y : F` with complementary
slackness `l i * g i xs = 0` and subgradients `u ∈ ∂f(xs)`, `v i ∈ ∂gᵢ(xs)` for the inner product
pairing with `u + ∑ i, l i • v i + Aᵀ y = 0`, where `Aᵀ` is the Hilbert adjoint. -/
theorem exists_kkt_of_slater {ι : Type*} [Fintype ι] {f : E → ℝ} {g : ι → E → ℝ}
    (A : E →L[ℝ] F) (b : F) (hf : ConvexOn ℝ univ f) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hslater : ∃ x, (∀ i, g i x < 0) ∧ A x = b) {xs : E}
    (hmin : IsMinOn f {x | (∀ i, g i x ≤ 0) ∧ A x = b} xs)
    (hxs : xs ∈ {x | (∀ i, g i x ≤ 0) ∧ A x = b}) :
    ∃ l : ι → ℝ, ∃ y : F, (∀ i, 0 ≤ l i) ∧ (∀ i, l i * g i xs = 0) ∧
      ∃ u ∈ subdifferential (innerₗ E) (fun x => (f x : EReal)) xs, ∃ v : ι → E,
        (∀ i, v i ∈ subdifferential (innerₗ E) (fun x => (g i x : EReal)) xs) ∧
        u + ∑ i, l i • v i + ContinuousLinearMap.adjoint A y = 0 := by
  obtain ⟨hxsg, hxsA⟩ := hxs
  subst hxsA
  -- the fiber `{x | A x = A xs}` is convex
  have hC : Convex ℝ {x | A x = A xs} := (convex_singleton (A xs)).linear_preimage A.toLinearMap
  obtain ⟨x₀, hx₀g, hx₀A⟩ := hslater
  obtain ⟨l, hl, hcs, hlag⟩ := exists_lagrange_multipliers_of_slater
    (hf.subset (subset_univ _) hC) (fun i => (hg i).subset (subset_univ _) hC) ⟨x₀, hx₀A, hx₀g⟩
    rfl hxsg (isMinOn_iff.2 fun x hx => isMinOn_iff.1 hmin x ⟨hx.2, hx.1⟩)
  -- `xs` minimizes the Lagrangian `f + ∑ i, l i * g i` on the fiber
  have hgl : ∀ i ∈ Finset.univ, ConvexOn ℝ univ fun z => l i * g i z :=
    fun i _ => by simpa only [smul_eq_mul] using (hg i).smul (hl i)
  have hsum : ConvexOn ℝ univ fun z => ∑ i, l i * g i z := convexOn_sum convex_univ hgl
  have hL : ConvexOn ℝ univ fun z => f z + ∑ i, l i * g i z := by
    simpa only [Pi.add_def] using hf.add hsum
  have hcs0 : ∑ i, l i * g i xs = 0 := Finset.sum_eq_zero fun i _ => hcs i
  obtain ⟨y, hy⟩ := A.exists_neg_adjoint_mem_subdifferential_of_isMinOn hL
    (isMinOn_iff.2 fun z hz => by rw [hcs0, add_zero]; exact hlag z hz)
  -- split the subgradient of the Lagrangian
  have h := subdifferential_innerₗ_add_of_continuousAt (f := fun z => (f z : EReal))
    (g := fun z => ((∑ i, l i * g i z : ℝ) : EReal)) hf.convex_epigraph_coe
    hsum.convex_epigraph_coe (x₀ := xs) (EReal.coe_ne_top _) (EReal.coe_ne_top _)
    (continuous_coe_real_ereal.comp hsum.locallyLipschitz.continuous).continuousAt xs
  simp only [Pi.add_def, ← EReal.coe_add] at h
  rw [h, subdifferential_innerₗ_coe_finsetSum _ hgl] at hy
  simp only [subdifferential_innerₗ_coe_const_mul (hl _) (hg _)] at hy
  obtain ⟨u, hu, w, hw, huw⟩ := hy
  obtain ⟨w', hw', rfl⟩ := (Set.mem_fintype_sum _ _).1 hw
  choose v hv hvv using fun i => Set.mem_smul_set.1 (hw' i)
  refine ⟨l, y, hl, hcs, u, hu, v, hv, ?_⟩
  beta_reduce at huw
  simp only [hvv, huw, neg_add_cancel]

end Necessity

end ContinuousLinearMap
