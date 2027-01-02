/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Marginals
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Pi

/-!
# Han's inequality for relative entropies

Let `P = ⊗ᵢ Pᵢ` be a product of `n` probability measures and `Q` a probability measure on the
product. For each coordinate `i` let `Q⁽ⁱ⁾` and `P⁽ⁱ⁾` be the marginals on all coordinates but
`i`. **Han's inequality** states `∑ᵢ D(Q⁽ⁱ⁾ ‖ P⁽ⁱ⁾) ≤ (n - 1) D(Q ‖ P)`. It is stated in `ℝ≥0∞`,
which avoids dividing by `n - 1`; for `n = 1` both sides are `0`, since the marginals live on a
point, and when `D(Q ‖ P) = ∞` and `n ≥ 2` the right side is `∞`.

The inequality is the case of all coordinates of
`MeasureTheory.Measure.sum_klDiv_map_restrict_erase_le`, which is deduced from the supermodularity
of the relative entropies of the marginals (`MeasureTheory.Measure.klDiv_map_restrict_add_le`). No
disintegration is needed, so the coordinate spaces are arbitrary measurable spaces.

For a finite measure `Q ≪ P` with density `g`, the partial integral `gᵢ` of `g` over coordinate `i`
is the conditional expectation of `g` given the other coordinates
(`TauCeti.condExp_comap_restrict_ae_eq`), so `D(Q⁽ⁱ⁾ ‖ P⁽ⁱ⁾)` is the integral `∫ klFun (gᵢ) dP`
(`MeasureTheory.Measure.toReal_klDiv_map_restrict`).

## Main results

* `MeasureTheory.Measure.toReal_klDiv_map_restrict`: the relative entropy of the marginals on all
  coordinates but `i` is `∫ klFun (gᵢ) dP`.
* `MeasureTheory.Measure.klDiv_map_restrict_le`: it is at most `D(Q ‖ P)`.
* `MeasureTheory.Measure.sum_toReal_klDiv_map_restrict_le`: Han's inequality in real form, for
  `D(Q ‖ P) < ∞`.
* `MeasureTheory.Measure.sum_klDiv_map_restrict_le`: **Han's inequality for relative entropies**.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), Theorem 4.9, p. 92 (for countable spaces), and
  p. 105.
-/

public section

open MeasureTheory InformationTheory Real Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]

/-- **The relative entropy of marginals.** For a finite measure `Q ≪ P = ⊗ⱼ Pⱼ` on a product of
probability spaces, the relative entropy of the marginals of `Q` and `P` on the coordinates other
than `i` is `∫ klFun (gᵢ) dP`, where `gᵢ x = ∫ (dQ/dP)(update x i y) dPᵢ(y)` integrates the
density over coordinate `i`. -/
theorem toReal_klDiv_map_restrict [DecidableEq ι] (Q : Measure (∀ i, α i)) [IsFiniteMeasure Q]
    (hQ : Q ≪ Measure.pi P) (i : ι) :
    (klDiv (Q.map (fun x j ↦ x j : (∀ i, α i) → ∀ j : {j // j ≠ i}, α j))
        (Measure.pi fun j : {j // j ≠ i} ↦ P j.val)).toReal =
      ∫ x, klFun (∫ y, (Q.rnDeriv (Measure.pi P) (update x i y)).toReal ∂P i)
        ∂Measure.pi P := by
  have hr : Measurable (fun (x : ∀ j, α j) (j : {j // j ≠ i}) ↦ x j) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  -- `Embedding.subtype` composes to the restriction map by definition.
  have hmp : MeasurePreserving (fun (x : ∀ j, α j) (j : {j // j ≠ i}) ↦ x j) (Measure.pi P)
      (Measure.pi fun j : {j // j ≠ i} ↦ P j.val) :=
    TauCeti.measurePreserving_pi_comp_embedding P (Embedding.subtype (· ≠ i))
  rw [← hmp.map_eq, toReal_klDiv_map_of_ac hQ hr]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.condExp_comap_restrict_ae_eq P i (integrable_toReal_rnDeriv (μ := Q))]
    with x hx using by rw [hx]

/-- **Data processing for marginals.** The relative entropy of the marginals of `Q` and
`P = ⊗ⱼ Pⱼ` on the coordinates other than `i` is at most `D(Q ‖ P)`. -/
theorem klDiv_map_restrict_le [DecidableEq ι] (Q : Measure (∀ i, α i)) [IsFiniteMeasure Q]
    (i : ι) :
    klDiv (Q.map (fun x j ↦ x j : (∀ i, α i) → ∀ j : {j // j ≠ i}, α j))
        (Measure.pi fun j : {j // j ≠ i} ↦ P j.val) ≤ klDiv Q (Measure.pi P) := by
  -- `Embedding.subtype` composes to the restriction map by definition.
  have hmp : MeasurePreserving (fun (x : ∀ j, α j) (j : {j // j ≠ i}) ↦ x j) (Measure.pi P)
      (Measure.pi fun j : {j // j ≠ i} ↦ P j.val) :=
    TauCeti.measurePreserving_pi_comp_embedding P (Embedding.subtype (· ≠ i))
  exact hmp.map_eq ▸ klDiv_map_le Q (Measure.pi P) hmp.measurable

/-- The marginal on the subtype `{j // j ≠ i}` has at most the relative entropy of the marginal on
the finite set `univ.erase i`. -/
private theorem klDiv_map_restrict_le_erase [DecidableEq ι] (Q : Measure (∀ i, α i))
    [IsFiniteMeasure Q] (i : ι) :
    klDiv (Q.map (fun x j ↦ x j : (∀ i, α i) → ∀ j : {j // j ≠ i}, α j))
        (Measure.pi fun j : {j // j ≠ i} ↦ P j.val) ≤
      klDiv (Q.map (Finset.univ.erase i).restrict)
        (Measure.pi fun j : ↥(Finset.univ.erase i) ↦ P j) := by
  let e : {j // j ≠ i} ↪ ↥(Finset.univ.erase i) :=
    Subtype.impEmbedding _ _ fun j hj ↦ Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
  have hmp := TauCeti.measurePreserving_pi_comp_embedding
    (fun j : ↥(Finset.univ.erase i) ↦ P j) e
  have h := klDiv_map_le (Q.map (Finset.univ.erase i).restrict)
    (Measure.pi fun j : ↥(Finset.univ.erase i) ↦ P j) hmp.measurable
  rwa [hmp.map_eq, map_map hmp.measurable (Finset.measurable_restrict _)] at h

/-- **Han's inequality for relative entropies.** For a probability measure `Q` on a product
`P = ⊗ᵢ Pᵢ` of `n` probability measures, with `Q⁽ⁱ⁾` and `P⁽ⁱ⁾` the marginals on all coordinates
but `i`, `∑ᵢ D(Q⁽ⁱ⁾ ‖ P⁽ⁱ⁾) ≤ (n - 1) D(Q ‖ P)` in `ℝ≥0∞` (Boucheron–Lugosi–Massart, Theorem 4.9,
there for countable spaces). For `n ≤ 1` both sides are `0`. -/
theorem sum_klDiv_map_restrict_le [DecidableEq ι] (Q : Measure (∀ i, α i))
    [IsProbabilityMeasure Q] :
    ∑ i, klDiv (Q.map (fun x j ↦ x j : (∀ i, α i) → ∀ j : {j // j ≠ i}, α j))
        (Measure.pi (fun j : {j // j ≠ i} ↦ P j.val) : Measure (∀ j : {j // j ≠ i}, α j.val)) ≤
      ((Fintype.card ι : ℝ≥0∞) - 1) * klDiv Q (Measure.pi P) := by
  have h := sum_klDiv_map_restrict_erase_le Q P Finset.univ
  rw [klDiv_map_restrict_univ, Finset.card_univ] at h
  exact (Finset.sum_le_sum fun i _ ↦ klDiv_map_restrict_le_erase Q i).trans h

/-- **Han's inequality, real form.** For a probability measure `Q` on a product `P = ⊗ᵢ Pᵢ` of `n`
probability measures with `D(Q ‖ P) < ∞`, the relative entropies of the marginals on all
coordinates but one satisfy `∑ᵢ D(Q⁽ⁱ⁾ ‖ P⁽ⁱ⁾) ≤ (n - 1) D(Q ‖ P)` as real numbers. -/
theorem sum_toReal_klDiv_map_restrict_le [DecidableEq ι] (Q : Measure (∀ i, α i))
    [IsProbabilityMeasure Q] (hD : klDiv Q (Measure.pi P) ≠ ∞) :
    ∑ i, (klDiv (Q.map (fun x j ↦ x j : (∀ i, α i) → ∀ j : {j // j ≠ i}, α j))
        (Measure.pi fun j : {j // j ≠ i} ↦ P j.val)).toReal ≤
      ((Fintype.card ι : ℝ) - 1) * (klDiv Q (Measure.pi P)).toReal := by
  have h := sum_klDiv_map_restrict_erase_add_le Q P (Finset.Subset.refl Finset.univ)
  rw [klDiv_map_restrict_univ, Finset.card_univ] at h
  grw [← Finset.sum_le_sum fun i _ ↦ klDiv_map_restrict_le_erase Q i] at h
  have hsum := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top (by finiteness) (le_self_add.trans h)) hD,
    ENNReal.toReal_sum fun i _ ↦ ne_top_of_le_ne_top hD (klDiv_map_restrict_le Q i),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hsum
  linarith

end MeasureTheory.Measure
