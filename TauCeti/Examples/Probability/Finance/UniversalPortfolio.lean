/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.Portfolio.Universal
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Dirichlet.Support

/-!
# Checks for Cover's bound on the universal portfolio

Cover's bound says that on `m` assets and nonnegative price relatives the wealth of a constant
rebalanced portfolio after `n` periods is at most `(n + m - 1).choose (m - 1)` times the universal
wealth. These checks cover:

* the bound is attained: on the market where only the asset `a` pays, and it pays `1` in every
  period, the portfolio that holds only `a` has wealth `1`, and the universal wealth is the inverse
  of the binomial coefficient;
* nonnegative price relatives are needed: on two assets with price relatives `1` and `-1`, after one
  period the first asset has wealth `1` and the universal wealth is `0`;
* cash and a stock that halves and doubles alternately: the portfolio `(1 / 2, 1 / 2)` has wealth
  `(9 / 8) ^ k` after `2 * k` periods, and by the bound the universal wealth exceeds `1` after
  `2 * k` periods for every `k ≥ 37`.

## References

* A. Blum and A. Kalai, *Universal portfolios with and without transaction costs*, Machine
  Learning 35 (1999), 193–205, p. 1, for the last market.
-/

public section

noncomputable section

open MeasureTheory Finset Matrix TauCeti.Probability

namespace TauCeti.Examples.UniversalPortfolio

/-- **Cover's bound is attained** when only the asset `a` pays, and it pays `1` in every period, by
the portfolio that holds only `a`. Its wealth is `1`. -/
theorem cover_bound_attained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (n : ℕ) :
    crpWealth (fun _ ↦ Pi.single a 1) n (Pi.single a 1) = 1 ∧
      (n + Fintype.card ι - 1).choose (Fintype.card ι - 1) *
        universalWealth (fun _ ↦ Pi.single a (1 : ℝ)) n = 1 := by
  have : Nonempty ι := ⟨a⟩
  have hc : ((n + Fintype.card ι - 1).choose (Fintype.card ι - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have h := integral_prod_pow_dirichletMeasure_one (Pi.single a n)
  have hp (y : ι → ℝ) : ∏ j, y j ^ (Pi.single a n : ι → ℕ) j = y a ^ n := by
    rw [Fintype.prod_eq_single a fun j hj ↦ by simp [hj], Pi.single_eq_same]
  rw [sum_pi_single', ite_eq_left (mem_univ a), Nat.multinomial_single] at h
  simp only [hp] at h
  simp [crpWealth_def, universalWealth_def, h, hc]

/-- Two assets with price relatives `1` and `-1` in every period. -/
def signedMarket : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, -1]

/-- **Nonnegative price relatives are needed in Cover's bound**: on `signedMarket`, after one period
the portfolio `(1, 0)` has wealth `1` and the universal wealth is `0`. -/
theorem signedMarket_wealth :
    crpWealth signedMarket 1 ![1, 0] = 1 ∧ universalWealth signedMarket 1 = 0 := by
  refine ⟨by simp [crpWealth_def, signedMarket], ?_⟩
  have hi (j : Fin 2) : Integrable (fun b : EuclideanSpace ℝ (Fin 2) ↦ b j)
      (uniformSimplex (Fin 2)) := integrable_dirichletMeasure_of_continuousOn (by fun_prop)
  have h (b : EuclideanSpace ℝ (Fin 2)) : crpWealth signedMarket 1 (fun j ↦ b j) = b 0 - b 1 := by
    simp [crpWealth_def, signedMarket, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  simp_rw [universalWealth_def, h]
  rw [integral_sub (hi 0) (hi 1), integral_eval_dirichletMeasure fun _ ↦ one_pos,
    integral_eval_dirichletMeasure fun _ ↦ one_pos, sub_self]

/-- Cash and a stock that halves in the even periods and doubles in the odd ones, counting from
`0`. -/
def switchingMarket (i : ℕ) : Fin 2 → ℝ := ![1, if Even i then 1 / 2 else 2]

/-- On `switchingMarket` the portfolio `(1 / 2, 1 / 2)` has wealth `(9 / 8) ^ k` after `2 * k`
periods. -/
theorem crpWealth_switchingMarket (k : ℕ) :
    crpWealth switchingMarket (2 * k) ![1 / 2, 1 / 2] = (9 / 8) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, crpWealth_succ, crpWealth_succ, ih, pow_succ,
      mul_assoc]
    congr 1
    norm_num [switchingMarket, dotProduct, Fin.sum_univ_two, Nat.even_add_one]

/-- On `switchingMarket` the universal wealth after `2 * k` periods exceeds `1` for `k ≥ 37`. -/
theorem one_lt_universalWealth_switchingMarket {k : ℕ} (hk : 37 ≤ k) :
    1 < universalWealth switchingMarket (2 * k) := by
  have hg : (2 * k + 1 : ℝ) < (9 / 8) ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk' : (37 : ℝ) ≤ k := mod_cast hk
      rw [pow_succ]
      push_cast
      linarith
  have hx (i : ℕ) (j : Fin 2) : 0 ≤ switchingMarket i j := by
    fin_cases j
    · simp [switchingMarket]
    · by_cases h : Even i <;> simp [switchingMarket, h]
  have hb : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ simplex (Fin 2) := by
    rw [mem_simplex_iff]
    norm_num [Fin.forall_fin_two, Fin.sum_univ_two]
  have h := crpWealth_le_choose_mul_universalWealth (n := 2 * k) (fun i _ ↦ hx i) hb
  rw [crpWealth_switchingMarket] at h
  norm_num at h
  by_contra! hu
  nlinarith

end TauCeti.Examples.UniversalPortfolio
