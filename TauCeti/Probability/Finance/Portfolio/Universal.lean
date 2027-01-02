/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Support

/-!
# Constant rebalanced portfolios and Cover's universal portfolio

A market sequence on the assets `ι` is a sequence `x : ℕ → ι → ℝ` of price relatives: one unit
invested in asset `j` in period `i` becomes `x i j` units. A portfolio `b` is a point of the
probability simplex `TauCeti.simplex ι`. The *constant rebalanced portfolio* `b` invests the
fraction `b j` of its wealth in asset `j` in every period, so that from initial wealth `1` it
holds `crpWealth x n b = ∏ i < n, b ⬝ᵥ x i` after `n` periods.

Cover's *universal portfolio* averages over all constant rebalanced portfolios with respect to the
uniform law on the simplex, Tau Ceti's Dirichlet law `dirichletMeasure` with every parameter `1`.
Its wealth after `n` periods is `universalWealth x n`, the average of `crpWealth x n b`, and in
period `n` it holds the portfolio `universalPortfolio x n`, the average of the portfolios `b`
weighted by the wealth `crpWealth x n b` they earned in the first `n` periods.

## Main definitions

* `TauCeti.crpWealth x n b`: the wealth of the constant rebalanced portfolio `b` after `n`
  periods.
* `TauCeti.uniformSimplex ι`: the uniform law on the simplex, as a measure on
  `EuclideanSpace ℝ ι`; it is the zero measure for empty `ι`.
* `TauCeti.universalWealth x n`: the average of `crpWealth x n b` under `uniformSimplex ι`.
* `TauCeti.universalPortfolio x n`: the universal portfolio of period `n`; it is the junk vector
  `0` when `universalWealth x n = 0`.

## Main results

* `TauCeti.universalPortfolio_dotProduct`: the return of the universal portfolio in period `n`
  is `universalWealth x (n + 1) / universalWealth x n`, for every market sequence.
* `TauCeti.prod_universalPortfolio_eq`: for nonempty `ι` and price relatives that are
  nonnegative in the periods before `n`, the wealth obtained by investing in the universal
  portfolios of the periods `0, …, n - 1` is `universalWealth x n` (Cover, Lemma 1).
* `TauCeti.integrable_crpWealth`, `TauCeti.integrable_mul_crpWealth`: the wealths `crpWealth x n b`
  and the weighted weights `b j * crpWealth x n b` are integrable under `uniformSimplex ι`.
* `TauCeti.universalPortfolio_mem_simplex`: for price relatives that are nonnegative in the
  periods before `n` and positive universal wealth after `n` periods, the universal portfolio of
  period `n` is a portfolio.
* `TauCeti.crpWealth_le_choose_mul_universalWealth`: **Cover's bound**. On `m` assets and for price
  relatives that are nonnegative in the periods before `n`, the wealth `crpWealth x n b` of every
  portfolio `b` is at most `(n + m - 1).choose (m - 1) * universalWealth x n`.
* `TauCeti.log_crpWealth_div_universalWealth_le`,
  `TauCeti.eventually_log_crpWealth_div_universalWealth_div_le`: the logarithm of the ratio of the
  two wealths is at most `(m - 1) * log (n + 1)`, so for nonnegative price relatives the growth rate
  of the universal portfolio is asymptotically at least that of every constant rebalanced portfolio,
  uniformly in `b` (Cover's universality).

## Implementation notes

The proof of Cover's bound goes through types. Both wealths expand as sums over the words
`w : Fin n → ι` that choose one asset per period, and the bound holds term by term: if the word has
counts `k`, then `∏ j, b j ^ k j` is at most `1 / multinomial k`, and its average under the uniform
law on the simplex is `1 / ((n + m - 1).choose (m - 1) * multinomial k)`. Blum and Kalai instead
compare `b` with the portfolios near it, whose uniform probability is a volume.

## References

* T. M. Cover, *Universal portfolios*, Mathematical Finance 1 (1991), 1–29, equation (3), p. 3,
  equation (7), p. 3, and Lemma 1, p. 6.
* A. Blum and A. Kalai, *Universal portfolios with and without transaction costs*, Machine
  Learning 35 (1999), 193–205, equation (1), p. 5, and Theorem 1, p. 5.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/OnlineLearning/UniversalPortfolio.lean`, declaration
`portfolioWealth_const_le_choose_mul_portfolioWealth_dirichletMeasurePi_one`,
for Cover's bound, stated there for the wealth of a sequence of portfolios given by its equations.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Matrix TauCeti.Probability
open scoped Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The wealth after `n` periods of the constant rebalanced portfolio `b` on the market sequence
`x`, from initial wealth `1`: the product of the returns `b ⬝ᵥ x i` over the periods `i < n`. -/
def crpWealth (x : ℕ → ι → ℝ) (n : ℕ) (b : ι → ℝ) : ℝ :=
  ∏ i ∈ range n, b ⬝ᵥ x i

/-- The wealth of a constant rebalanced portfolio is the product of its returns. -/
theorem crpWealth_def (x : ℕ → ι → ℝ) (n : ℕ) (b : ι → ℝ) :
    crpWealth x n b = ∏ i ∈ range n, b ⬝ᵥ x i :=
  (rfl)

/-- Before the first period the wealth is the initial wealth `1`. -/
@[simp]
theorem crpWealth_zero (x : ℕ → ι → ℝ) (b : ι → ℝ) : crpWealth x 0 b = 1 := by
  rw [crpWealth_def, range_zero, prod_empty]

/-- In period `n` the wealth of a constant rebalanced portfolio is multiplied by its return. -/
theorem crpWealth_succ (x : ℕ → ι → ℝ) (n : ℕ) (b : ι → ℝ) :
    crpWealth x (n + 1) b = crpWealth x n b * (b ⬝ᵥ x n) := by
  rw [crpWealth_def, crpWealth_def, prod_range_succ]

/-- The wealth of a constant rebalanced portfolio is a continuous function of the portfolio. -/
@[fun_prop]
theorem continuous_crpWealth (x : ℕ → ι → ℝ) (n : ℕ) : Continuous (crpWealth x n) := by
  simp only [funext (crpWealth_def x n), dotProduct]
  fun_prop

/-- A portfolio with nonnegative weights earns nonnegative wealth after `n` periods on a market
sequence whose price relatives in these periods are nonnegative. -/
theorem crpWealth_nonneg {x : ℕ → ι → ℝ} {n : ℕ} (hx : ∀ i < n, ∀ j, 0 ≤ x i j) {b : ι → ℝ}
    (hb : ∀ j, 0 ≤ b j) : 0 ≤ crpWealth x n b :=
  prod_nonneg fun i hi ↦ sum_nonneg fun j _ ↦ mul_nonneg (hb j) (hx i (mem_range.mp hi) j)

variable (ι) in
/-- The uniform law on the portfolio simplex: the Dirichlet law with every parameter `1`, a
measure on `EuclideanSpace ℝ ι`. It is the zero measure for empty `ι`. -/
abbrev uniformSimplex : Measure (EuclideanSpace ℝ ι) :=
  dirichletMeasure fun _ ↦ (1 : ℝ)

/-- On a nonempty set of assets the uniform law on the simplex is a probability measure. -/
instance [Nonempty ι] : IsProbabilityMeasure (uniformSimplex ι) :=
  isProbabilityMeasure_dirichletMeasure fun _ ↦ one_pos

/-- The wealth after `n` periods of Cover's universal portfolio: the average of the wealths
`crpWealth x n b` of the constant rebalanced portfolios under the uniform law on the simplex. -/
def universalWealth (x : ℕ → ι → ℝ) (n : ℕ) : ℝ :=
  ∫ b, crpWealth x n (fun j ↦ b j) ∂uniformSimplex ι

/-- The universal wealth is the average constant rebalanced wealth. -/
theorem universalWealth_def (x : ℕ → ι → ℝ) (n : ℕ) :
    universalWealth x n = ∫ b, crpWealth x n (fun j ↦ b j) ∂uniformSimplex ι :=
  (rfl)

/-- Cover's universal portfolio for period `n` (counting from `0`): coordinate `j` is the
average of `b j` weighted by the wealth `crpWealth x n b` earned in the first `n` periods. When
`universalWealth x n = 0` it is the junk vector `0`. -/
def universalPortfolio (x : ℕ → ι → ℝ) (n : ℕ) (j : ι) : ℝ :=
  (∫ b, b j * crpWealth x n (fun k ↦ b k) ∂uniformSimplex ι) / universalWealth x n

/-- Coordinate `j` of the universal portfolio is the wealth-weighted mean of `b j`. -/
theorem universalPortfolio_def (x : ℕ → ι → ℝ) (n : ℕ) (j : ι) :
    universalPortfolio x n j =
      (∫ b, b j * crpWealth x n (fun k ↦ b k) ∂uniformSimplex ι) / universalWealth x n :=
  (rfl)

/-- Before the first period the universal wealth is the initial wealth `1`, on a nonempty set of
assets. -/
@[simp]
theorem universalWealth_zero [Nonempty ι] (x : ℕ → ι → ℝ) : universalWealth x 0 = 1 := by
  simp [universalWealth_def]

/-- Under the uniform law on the simplex, the constant rebalanced wealth after `n` periods is
almost surely nonnegative on a market sequence whose price relatives in these periods are
nonnegative. -/
theorem ae_crpWealth_nonneg {x : ℕ → ι → ℝ} {n : ℕ} (hx : ∀ i < n, ∀ j, 0 ≤ x i j) :
    ∀ᵐ b ∂uniformSimplex ι, 0 ≤ crpWealth x n (fun j ↦ b j) := by
  filter_upwards [ae_pos_dirichletMeasure] with b hb
  exact crpWealth_nonneg hx fun j ↦ (hb j).le

/-- The universal wealth after `n` periods is nonnegative on a market sequence whose price
relatives in these periods are nonnegative. -/
theorem universalWealth_nonneg {x : ℕ → ι → ℝ} {n : ℕ} (hx : ∀ i < n, ∀ j, 0 ≤ x i j) :
    0 ≤ universalWealth x n :=
  integral_nonneg_of_ae (ae_crpWealth_nonneg hx)

/-- The constant rebalanced wealth is integrable against the uniform law on the simplex. -/
theorem integrable_crpWealth (x : ℕ → ι → ℝ) (n : ℕ) :
    Integrable (fun b : EuclideanSpace ℝ ι ↦ crpWealth x n (fun k ↦ b k)) (uniformSimplex ι) :=
  integrable_dirichletMeasure_of_continuousOn (by fun_prop)

/-- The wealth-weighted weight `b j * crpWealth x n b` is integrable against the uniform law on
the simplex. -/
theorem integrable_mul_crpWealth (x : ℕ → ι → ℝ) (n : ℕ) (j : ι) :
    Integrable (fun b : EuclideanSpace ℝ ι ↦ b j * crpWealth x n (fun k ↦ b k))
      (uniformSimplex ι) :=
  integrable_dirichletMeasure_of_continuousOn (by fun_prop)

/-- Pairing the unnormalized universal portfolio with a vector `y` gives the average of
`crpWealth x n b * (b ⬝ᵥ y)`. -/
private theorem sum_integral_mul_crpWealth_mul (x : ℕ → ι → ℝ) (n : ℕ) (y : ι → ℝ) :
    ∑ j, (∫ b, b j * crpWealth x n (fun k ↦ b k) ∂uniformSimplex ι) * y j =
      ∫ b, crpWealth x n (fun k ↦ b k) * ((fun k ↦ b k) ⬝ᵥ y) ∂uniformSimplex ι := by
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ fun j _ ↦ (integrable_mul_crpWealth x n j).mul_const _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  simp only [dotProduct, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The return of the universal portfolio in period `n` is the ratio
`universalWealth x (n + 1) / universalWealth x n` of consecutive universal wealths, for every
market sequence; both sides are `0` when `universalWealth x n = 0`. -/
theorem universalPortfolio_dotProduct (x : ℕ → ι → ℝ) (n : ℕ) :
    universalPortfolio x n ⬝ᵥ x n = universalWealth x (n + 1) / universalWealth x n := by
  simp only [dotProduct, universalPortfolio_def, div_mul_eq_mul_div, ← sum_div,
    sum_integral_mul_crpWealth_mul, universalWealth_def x (n + 1), crpWealth_succ]

/-- On a market sequence whose price relatives before period `n` are nonnegative, a vanishing
universal wealth after `n` periods stays `0` in the next period. -/
private theorem universalWealth_succ_eq_zero {x : ℕ → ι → ℝ} {n : ℕ}
    (hx : ∀ i < n, ∀ j, 0 ≤ x i j) (h : universalWealth x n = 0) :
    universalWealth x (n + 1) = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_crpWealth_nonneg hx)
    (integrable_crpWealth x n)).mp h
  rw [universalWealth_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with b hb
  rw [crpWealth_succ, hb, Pi.zero_apply, zero_mul]

/-- **Cover's Lemma 1.** On a nonempty set of assets and a market sequence with nonnegative price
relatives in the periods before `n`, investing in the universal portfolios of the periods
`0, …, n - 1` turns the initial wealth `1` into `universalWealth x n`. -/
theorem prod_universalPortfolio_eq [Nonempty ι] (x : ℕ → ι → ℝ) (n : ℕ)
    (hx : ∀ i < n, ∀ j, 0 ≤ x i j) :
    ∏ i ∈ range n, universalPortfolio x i ⬝ᵥ x i = universalWealth x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx' : ∀ i < n, ∀ j, 0 ≤ x i j := fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)
    rw [prod_range_succ, ih hx', universalPortfolio_dotProduct]
    rcases eq_or_ne (universalWealth x n) 0 with h | h
    · rw [h, zero_mul, universalWealth_succ_eq_zero hx' h]
    · exact mul_div_cancel₀ _ h

/-- On a market sequence whose price relatives before period `n` are nonnegative, the universal
portfolio of period `n` lies in the probability simplex whenever the universal wealth after `n`
periods is positive. -/
theorem universalPortfolio_mem_simplex {x : ℕ → ι → ℝ} {n : ℕ} (hx : ∀ i < n, ∀ j, 0 ≤ x i j)
    (hpos : 0 < universalWealth x n) : universalPortfolio x n ∈ simplex ι := by
  rw [mem_simplex_iff]
  refine ⟨fun j ↦ div_nonneg (integral_nonneg_of_ae ?_) hpos.le, ?_⟩
  · filter_upwards [ae_pos_dirichletMeasure, ae_crpWealth_nonneg hx] with b hb hW
    exact mul_nonneg (hb j).le hW
  · simp only [universalPortfolio_def, ← sum_div]
    rw [div_eq_one_iff_eq hpos.ne', ← integral_finsetSum _ fun j _ ↦ integrable_mul_crpWealth x n j,
      universalWealth_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_sum_eq_one_dirichletMeasure] with b hb
    rw [← sum_mul, hb, one_mul]

/-! ### Cover's bound -/

/-- **Expansion of the constant rebalanced wealth over words.** The wealth after `n` periods is the
sum over the words `w : Fin n → ι`, which choose one asset per period, of the product of the chosen
price relatives times `∏ j, b j ^ k j`, where `k j` is the number of periods in which `w` chooses
`j`. -/
theorem crpWealth_eq_sum [DecidableEq ι] (x : ℕ → ι → ℝ) (n : ℕ) (b : ι → ℝ) :
    crpWealth x n b =
      ∑ w : Fin n → ι, (∏ j, b j ^ #{i : Fin n | w i = j}) * ∏ i : Fin n, x i (w i) := by
  simp only [crpWealth_def, prod_range, dotProduct, prod_univ_sum, Fintype.piFinset_univ,
    prod_mul_distrib]
  refine sum_congr rfl fun w _ ↦ congrArg (· * _) ?_
  exact (prod_fiberwise' univ w b).symm.trans (prod_congr rfl fun j _ ↦ prod_const _)

/-- On `m = Fintype.card ι` assets and for exponents `k` with sum `n`, the monomial
`∏ j, b j ^ k j` of a portfolio `b` is at most `(n + m - 1).choose (m - 1)` times its average under
the uniform law on the simplex. -/
theorem prod_pow_le_choose_mul_integral_prod_pow_uniformSimplex {b : ι → ℝ} (hb : b ∈ simplex ι)
    (k : ι → ℕ) :
    ∏ j, b j ^ k j ≤ (∑ j, k j + Fintype.card ι - 1).choose (Fintype.card ι - 1) *
      ∫ y, (∏ j, y j ^ k j) ∂uniformSimplex ι := by
  have : Nonempty ι := nonempty_of_mem_simplex hb
  have hc : ((∑ j, k j + Fintype.card ι - 1).choose (Fintype.card ι - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  rw [integral_prod_pow_dirichletMeasure_one, mul_inv, mul_inv_cancel_left₀ hc, ← one_div,
    le_div_iff₀' (Nat.cast_pos.2 (Nat.multinomial_pos _ _))]
  exact Nat.multinomial_mul_prod_pow_le_one univ k (fun j _ ↦ (mem_simplex_iff.1 hb).1 j)
    (mem_simplex_iff.1 hb).2.le

/-- **Cover's bound.** On `m = Fintype.card ι` assets and a market sequence with nonnegative price
relatives in the periods before `n`, the wealth after `n` periods of every constant rebalanced
portfolio `b` is at most `(n + m - 1).choose (m - 1)` times the universal wealth. -/
theorem crpWealth_le_choose_mul_universalWealth {x : ℕ → ι → ℝ} {n : ℕ}
    (hx : ∀ i < n, ∀ j, 0 ≤ x i j) {b : ι → ℝ} (hb : b ∈ simplex ι) :
    crpWealth x n b ≤
      (n + Fintype.card ι - 1).choose (Fintype.card ι - 1) * universalWealth x n := by
  classical
  simp only [universalWealth_def, crpWealth_eq_sum]
  rw [integral_finsetSum _ fun w _ ↦ (integrable_prod_pow_dirichletMeasure _ _).mul_const _,
    mul_sum]
  refine sum_le_sum fun w _ ↦ ?_
  rw [integral_mul_const, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ ↦ hx i i.isLt _)
  have hw : ∑ j, #{i : Fin n | w i = j} = n := by
    simpa using (card_eq_sum_card_fiberwise (f := w) (s := univ) (t := univ) (by simp)).symm
  simpa only [hw] using
    prod_pow_le_choose_mul_integral_prod_pow_uniformSimplex hb fun j ↦ #{i : Fin n | w i = j}

/-- On `m = Fintype.card ι` assets and a market sequence with nonnegative price relatives in the
periods before `n`, the logarithm of the ratio of the wealth of a constant rebalanced portfolio to
the universal wealth is at most `(m - 1) * log (n + 1)`. If one of the two wealths is `0`, the
logarithm has the junk value `0`. -/
theorem log_crpWealth_div_universalWealth_le {x : ℕ → ι → ℝ} {n : ℕ}
    (hx : ∀ i < n, ∀ j, 0 ≤ x i j) {b : ι → ℝ} (hb : b ∈ simplex ι) :
    Real.log (crpWealth x n b / universalWealth x n) ≤
      (Fintype.card ι - 1) * Real.log (n + 1) := by
  have : Nonempty ι := nonempty_of_mem_simplex hb
  have hU := universalWealth_nonneg hx
  rw [← Nat.cast_pred Fintype.card_pos, ← Real.log_pow]
  rcases (div_nonneg (crpWealth_nonneg hx (mem_simplex_iff.1 hb).1) hU).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (one_le_pow₀ (by simp))
  refine Real.log_le_log h (div_le_of_le_mul₀ hU (by positivity) ?_)
  refine (crpWealth_le_choose_mul_universalWealth hx hb).trans (mul_le_mul_of_nonneg_right ?_ hU)
  rw [Nat.add_sub_assoc Fintype.card_pos]
  exact_mod_cast Nat.choose_add_le_add_one_pow _ _

/-- **Universality of Cover's portfolio.** On a market sequence with nonnegative price relatives,
for every `ε > 0` and all large `n`, the growth rate `log (crpWealth x n b) / n` of every constant
rebalanced portfolio `b` exceeds that of the universal portfolio by at most `ε`, where `n` does not
depend on `b`. The difference of the two rates is written as the logarithm of a ratio, which has the
junk value `0` if one of the two wealths is `0`. -/
theorem eventually_log_crpWealth_div_universalWealth_div_le {x : ℕ → ι → ℝ}
    (hx : ∀ i j, 0 ≤ x i j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b ∈ simplex ι,
      Real.log (crpWealth x n b / universalWealth x n) / n ≤ ε := by
  have h : Tendsto (fun n : ℕ ↦ (Fintype.card ι - 1) * Real.log (n + 1) / n) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (Real.tendsto_log_add_one_div_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul (Fintype.card ι - 1 : ℝ)
  filter_upwards [h.eventually_le_const hε] with n hn b hb
  refine le_trans ?_ hn
  gcongr
  exact log_crpWealth_div_universalWealth_le (fun i _ ↦ hx i) hb

end TauCeti
