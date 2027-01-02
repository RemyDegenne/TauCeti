/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.Conditional
public import TauCeti.MeasureTheory.MeasurableSpace.Sum
import TauCeti.InformationTheory.PartitionEntropy.Finite

/-!
# Restricting a label to a set

Restricting a finite label `a` to a set `F`, that is, keeping `a x` on `F` and lumping `Fᶜ` into
one extra atom, costs a conditional entropy of at most `μ Fᶜ * log (card ι)`. This is one of the
partition estimates behind Goodwyn's inequality `h_μ(T) ≤ h_top(T)`: for a weakly regular measure
every atom of `a` contains a closed set of nearly full measure
(`Measurable.exists_isClosed_measure_compl_iUnion_le`), so restricting `a` to the union of these
closed sets has arbitrarily small conditional entropy, while the atoms of the restriction other
than the lumped one are closed.

A countable label `b` of infinite entropy is restricted to the preimage of a finite set `s` of its
values. The restriction has finite entropy, at least the sum of the contributions of the atoms of
`b` with values in `s`, and conditioning a finite label `a` on the restriction instead of `b`
increases the conditional entropy by at most `μ (b ⁻¹' s)ᶜ * log (card ι)`.

## Main results

* `TauCeti.restrictLabel a F`: the label equal to `a` on `F` and to `Sum.inr ()` off `F`, with
  atoms `TauCeti.preimage_restrictLabel_inl` and `TauCeti.preimage_restrictLabel_inr`.
* `TauCeti.conditionalPartitionEntropy_restrictLabel_le`:
  `H(a | restrictLabel a F) ≤ μ Fᶜ * log (card ι)`.
* `TauCeti.conditionalPartitionEntropy_restrictLabel_preimage_le`:
  `H(a | restrictLabel b (b ⁻¹' t)) ≤ H(a | b) + μ (b ⁻¹' t)ᶜ * log (card ι)`.
* `TauCeti.countablePartitionEntropy_restrictLabel_preimage_ne_top` and
  `TauCeti.sum_ofReal_negMulLog_le_countablePartitionEntropy_restrictLabel`: the entropy of the
  restriction of a label to the preimage of a finite set of values is finite, and at least the
  contribution of the atoms kept.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, §4.6.3, pp. 122–123.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X ι κ : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-- The restriction of the label `a` to the set `F`: equal to `Sum.inl (a x)` on `F` and to
`Sum.inr ()` off `F`, so that `Fᶜ` becomes a single atom. -/
noncomputable def restrictLabel (a : X → ι) (F : Set X) : X → ι ⊕ Unit :=
  open Classical in fun x ↦ if x ∈ F then Sum.inl (a x) else Sum.inr ()

@[simp]
theorem restrictLabel_of_mem {a : X → ι} {F : Set X} {x : X} (hx : x ∈ F) :
    restrictLabel a F x = Sum.inl (a x) := by
  simp [restrictLabel, hx]

@[simp]
theorem restrictLabel_of_notMem {a : X → ι} {F : Set X} {x : X} (hx : x ∉ F) :
    restrictLabel a F x = Sum.inr () := by
  simp [restrictLabel, hx]

/-- The atom of `restrictLabel a F` with value `Sum.inl i` is `F ∩ a ⁻¹' {i}`. -/
@[simp]
theorem preimage_restrictLabel_inl (a : X → ι) (F : Set X) (i : ι) :
    restrictLabel a F ⁻¹' {Sum.inl i} = F ∩ a ⁻¹' {i} := by
  ext x
  by_cases hx : x ∈ F <;> simp [hx]

/-- The lumped atom of `restrictLabel a F` is `Fᶜ`. -/
@[simp]
theorem preimage_restrictLabel_inr (a : X → ι) (F : Set X) :
    restrictLabel a F ⁻¹' {Sum.inr ()} = Fᶜ := by
  ext x
  by_cases hx : x ∈ F <;> simp [hx]

/-- The restriction of a measurable label to a measurable set is measurable. -/
theorem measurable_restrictLabel [MeasurableSpace ι] {a : X → ι} (ha : Measurable a) {F : Set X}
    (hF : MeasurableSet F) : Measurable (restrictLabel a F) := by
  unfold restrictLabel
  exact Measurable.ite hF (measurable_inl.comp ha) measurable_const

/-- For every measure, the restriction of a label to the preimage of a finite set of its values
has finite entropy: it takes finitely many values. -/
theorem countablePartitionEntropy_restrictLabel_preimage_ne_top (μ : Measure X) (b : X → κ)
    (s : Finset κ) : countablePartitionEntropy μ (restrictLabel b (b ⁻¹' s)) ≠ ∞ := by
  rw [countablePartitionEntropy_def, tsum_eq_sum (s := s.disjSum Finset.univ)]
  · exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top
  rintro (j | _) hj
  · have hjs : j ∉ (s : Set κ) := by simpa using hj
    simp [← preimage_inter, inter_singleton_eq_empty.2 hjs]
  · simp at hj

/-- Restricting a label `b` to the preimage of a finite set `s` of its values keeps the atoms with
values in `s`, and so their contributions to the entropy. -/
theorem sum_ofReal_negMulLog_le_countablePartitionEntropy_restrictLabel (μ : Measure X)
    (b : X → κ) (s : Finset κ) :
    ∑ j ∈ s, ENNReal.ofReal (Real.negMulLog (μ.real (b ⁻¹' {j}))) ≤
      countablePartitionEntropy μ (restrictLabel b (b ⁻¹' s)) := by
  rw [countablePartitionEntropy_def]
  refine le_trans (le_of_eq ?_) (sum_le_tsum (s.map Function.Embedding.inl))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.Embedding.inl_apply, preimage_restrictLabel_inl,
    inter_eq_right.2 (preimage_mono (singleton_subset_iff.2 hj))]

section Conditional

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] {a : X → ι} {b : X → κ}

/-- The conditional entropy of a label into a finite type given `restrictLabel b F` is at most the
contribution of the atoms of `b` inside `F`, plus `μ Fᶜ * log (card ι)`. -/
private theorem conditionalPartitionEntropy_restrictLabel_le_tsum_add (ha : Measurable a)
    (hb : Measurable b) {F : Set X} (hF : MeasurableSet F) :
    conditionalPartitionEntropy μ a (restrictLabel b F) ≤
      ∑' j, μ (F ∩ b ⁻¹' {j}) * countablePartitionEntropy μ[|F ∩ b ⁻¹' {j}] a +
        μ Fᶜ * ENNReal.ofReal (Real.log (Fintype.card ι)) := by
  rw [conditionalPartitionEntropy_eq_tsum_cond _ (measurable_restrictLabel hb hF),
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, tsum_fintype (β := Unit)]
  simp only [preimage_restrictLabel_inl, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit, preimage_restrictLabel_inr]
  gcongr
  simpa using countablePartitionEntropy_le_ofReal_log_card (μ := μ[|Fᶜ]) ha Finset.univ
    fun x ↦ Finset.mem_univ (a x)

/-- **Cost of restricting a label.** For every measure, a measurable label `a` into a finite type
and a measurable set `F`, `H(a | restrictLabel a F) ≤ μ Fᶜ * log (card ι)`: on the
atoms inside `F` the label `a` is constant. -/
theorem conditionalPartitionEntropy_restrictLabel_le (ha : Measurable a) {F : Set X}
    (hF : MeasurableSet F) :
    conditionalPartitionEntropy μ a (restrictLabel a F) ≤
      μ Fᶜ * ENNReal.ofReal (Real.log (Fintype.card ι)) := by
  refine (conditionalPartitionEntropy_restrictLabel_le_tsum_add ha ha hF).trans_eq ?_
  -- On an atom inside `F` the label `a` is constant.
  have hin (i : ι) : countablePartitionEntropy μ[|F ∩ a ⁻¹' {i}] a = 0 := by
    rw [countablePartitionEntropy_congr_ae (a' := fun _ ↦ i), countablePartitionEntropy_const]
    filter_upwards [ae_cond_mem (hF.inter (ha (measurableSet_singleton i)))] with x hx
    exact hx.2
  simp [hin]

/-- **Cost of restricting the conditioning label.** For every measure, a measurable label `a` into
a finite type, a measurable label `b` and a measurable set `t` of values of `b`, lumping the values
of `b` outside `t` increases the conditional entropy `H(a | b)` by at most
`μ (b ⁻¹' t)ᶜ * log (card ι)`. -/
theorem conditionalPartitionEntropy_restrictLabel_preimage_le (ha : Measurable a)
    (hb : Measurable b) {t : Set κ} (ht : MeasurableSet t) :
    conditionalPartitionEntropy μ a (restrictLabel b (b ⁻¹' t)) ≤
      conditionalPartitionEntropy μ a b +
        μ (b ⁻¹' t)ᶜ * ENNReal.ofReal (Real.log (Fintype.card ι)) := by
  refine (conditionalPartitionEntropy_restrictLabel_le_tsum_add ha hb (hb ht)).trans ?_
  rw [conditionalPartitionEntropy_eq_tsum_cond a hb]
  refine add_le_add (tsum_le_tsum fun j ↦ ?_) le_rfl
  by_cases hj : j ∈ t
  · rw [inter_eq_right.2 (preimage_mono (singleton_subset_iff.2 hj))]
  · simp [← preimage_inter, inter_singleton_eq_empty.2 hj]

end Conditional

end TauCeti
