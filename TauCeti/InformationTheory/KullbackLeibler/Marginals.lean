/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.ProductMeasure
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Relative entropies of the marginals with respect to a product law

Let `μ` be a finite measure on a product `∀ i, X i` and let `ν i` be probability measures. For a
finite set `s` of coordinates, write `F s` for the relative entropy of the marginal of `μ` on the
coordinates in `s` with respect to the product of the `ν i`, `i ∈ s`:

`F s = klDiv (μ.map s.restrict) (Measure.pi fun i : s ↦ ν i)`.

This file proves that `F` is nondecreasing and supermodular,

`F s + F t ≤ F (s ∪ t) + F (s ∩ t)`.

If `μ` is a probability measure then `F ∅ = 0`, and two consequences follow. First, `F` is
superadditive over disjoint sets of coordinates. For a random field on a lattice, seen through cells
or blocks of cells, this bounds the relative entropy on a large cube below by the sum of those on
disjoint smaller cubes, which is how the relative entropy per unit volume has a limit equal to a
supremum. Second, the marginals on the sets `t \ {i}`, `i ∈ t`, satisfy Han's inequality
`∑ i ∈ t, F (t \ {i}) ≤ (#t - 1) * F t`.

The index type and the measurable spaces `X i` are arbitrary. All results are in `ℝ≥0∞`, and no
relative entropy is assumed to be finite.

## Main results

* `MeasureTheory.Measure.klDiv_map_restrict_mono`: `F` is nondecreasing.
* `MeasureTheory.Measure.klDiv_map_restrict_union`: the chain rule for `F (s ∪ t)`, for disjoint `s`
  and `t`.
* `MeasureTheory.Measure.klDiv_map_restrict_add_le`: **supermodularity**.
* `MeasureTheory.Measure.sum_klDiv_map_restrict_le_of_pairwiseDisjoint`: **superadditivity** over
  pairwise disjoint sets of coordinates, for a probability measure.
* `MeasureTheory.Measure.sum_klDiv_map_restrict_erase_le`: **Han's inequality** for the marginals,
  for a probability measure. `TauCeti.MeasureTheory.Integral.Entropy.Han` has the form for all the
  coordinates of a finite product.

## Implementation notes

The proof uses no conditional law, so no space has to be standard Borel. For disjoint `s` and `t`,
the chain rule against a product (`TauCeti.klDiv_eq_klDiv_fst_add_klDiv_prod`) writes `F (s ∪ t)`
as the sum of `F s` and of the relative entropy of the joint law of the marginals on `s` and `t`
with respect to the product of the marginal of `μ` on `s` and of the `ν i`, `i ∈ t`. By data
processing the second term is nondecreasing in `s`, which gives the supermodularity.

## References

* T. S. Han, *Nonnegative entropy measures of multivariate symmetric correlations*, Inform. and
  Control 36 (1978), 133–156, for the submodularity of the entropy.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter, 2011, Theorem (15.12),
  p. 314, for the use of superadditivity over cubes of a lattice.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/InformationTheory/KullbackLeibler/Marginals.lean`, declarations
`InformationTheory.monotone_klDiv_map_restrict`, `InformationTheory.klDiv_map_domRestrict_union`,
`InformationTheory.klDiv_map_domRestrict_add_le` and `InformationTheory.klDiv_map_restrict_add_le`.
There the chain rule and the supermodularity are proved for arbitrary sets of coordinates and
infinite product measures, and then specialised to finite sets. Here they are proved directly for
finite sets.
-/

public section

open InformationTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : Measure (∀ i, X i)) (ν : ∀ i, Measure (X i)) {s t : Finset ι}

/-- The marginal of a probability measure on the empty set of coordinates has relative entropy zero
with respect to the empty product. -/
@[simp]
theorem klDiv_map_restrict_empty [IsProbabilityMeasure μ] :
    klDiv (μ.map (∅ : Finset ι).restrict) (Measure.pi fun i : (∅ : Finset ι) ↦ ν i) = 0 := by
  have : IsProbabilityMeasure (μ.map (∅ : Finset ι).restrict) :=
    (isProbabilityMeasure_map_iff (Finset.measurable_restrict _).aemeasurable).2 inferInstance
  rw [pi_of_empty, klDiv_eq_zero_iff]
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  · simp [h.eq_univ]

/-- For finitely many coordinates, the marginal on all of them has the relative entropy of the
measure itself. -/
@[simp]
theorem klDiv_map_restrict_univ [Fintype ι] [SigmaFinite μ] [∀ i, SigmaFinite (ν i)] :
    klDiv (μ.map (Finset.univ : Finset ι).restrict)
      (Measure.pi fun i : (Finset.univ : Finset ι) ↦ ν i) = klDiv μ (Measure.pi ν) := by
  have hν := (TauCeti.measurePreserving_pi_comp_equiv ν
    (Equiv.subtypeUnivEquiv (p := (· ∈ (Finset.univ : Finset ι))) Finset.mem_univ)).map_eq
  -- Composing with the inclusion of `univ` is the restriction to `univ`, by definition.
  refine (congrArg _ hν.symm).trans (klDiv_map_of_leftInverse μ (Measure.pi ν)
    (Finset.measurable_restrict _) (g := fun y i ↦ y ⟨i, Finset.mem_univ i⟩)
    (Measurable.of_eval fun i ↦ measurable_pi_apply _) fun _ ↦ rfl)

variable [∀ i, IsProbabilityMeasure (ν i)]

/-- The relative entropies of the marginals of a finite measure `μ` with respect to a product of
probability measures are nondecreasing in the set of coordinates. -/
theorem klDiv_map_restrict_mono [IsFiniteMeasure μ] (hst : s ⊆ t) :
    klDiv (μ.map s.restrict) (Measure.pi fun i : s ↦ ν i) ≤
      klDiv (μ.map t.restrict) (Measure.pi fun i : t ↦ ν i) := by
  have hμ : μ.map s.restrict = (μ.map t.restrict).map (Finset.restrict₂ hst) := by
    rw [map_map (Finset.measurable_restrict₂ hst) t.measurable_restrict,
      Finset.restrict₂_comp_restrict]
  have hν : Measure.pi (fun i : s ↦ ν i) =
      (Measure.pi fun i : t ↦ ν i).map (Finset.restrict₂ hst) :=
    isProjectiveMeasureFamily_pi ν t s hst
  rw [hμ, hν]
  exact klDiv_map_le _ _ (Finset.measurable_restrict₂ hst)

/-- **Chain rule for the marginals.** For disjoint sets `s` and `t` of coordinates, the relative
entropy of the marginal of `μ` on `s ∪ t` with respect to the product of the `ν i` is that of the
marginal on `s`, plus the relative entropy of the joint law of the marginals on `s` and `t` with
respect to the product of the marginal of `μ` on `s` and of the `ν i`, `i ∈ t`. -/
theorem klDiv_map_restrict_union [DecidableEq ι] [IsFiniteMeasure μ] (hst : Disjoint s t) :
    klDiv (μ.map (s ∪ t).restrict) (Measure.pi fun i : ↥(s ∪ t) ↦ ν i) =
      klDiv (μ.map s.restrict) (Measure.pi fun i : s ↦ ν i) +
        klDiv (μ.map fun x ↦ (s.restrict x, t.restrict x))
          ((μ.map s.restrict).prod (Measure.pi fun i : t ↦ ν i)) := by
  let e := MeasurableEquiv.piFinsetUnion X hst
  have he : e ∘ (fun x ↦ (s.restrict x, t.restrict x)) = (s ∪ t).restrict := by
    funext x i
    rcases Finset.mem_union.1 i.property with hi | hi
    · exact Equiv.piFinsetUnion_left X hst hi i.property
    · exact Equiv.piFinsetUnion_right X hst hi i.property
  rw [← he, ← map_map e.measurable (s.measurable_restrict.prodMk t.measurable_restrict),
    ← (measurePreserving_piFinsetUnion hst ν).map_eq, klDiv_map_measurableEquiv,
    TauCeti.klDiv_eq_klDiv_fst_add_klDiv_prod,
    fst_map_prodMk s.measurable_restrict t.measurable_restrict]

/-- **Supermodularity of the relative entropies of the marginals.** Write `F s` for the relative
entropy of the marginal on the coordinates in `s` of a finite measure `μ` on a product, with respect
to the product of the probability measures `ν i`, `i ∈ s`. Then
`F s + F t ≤ F (s ∪ t) + F (s ∩ t)`, infinite values included. -/
theorem klDiv_map_restrict_add_le [DecidableEq ι] [IsFiniteMeasure μ] (s t : Finset ι) :
    klDiv (μ.map s.restrict) (Measure.pi fun i : s ↦ ν i) +
        klDiv (μ.map t.restrict) (Measure.pi fun i : t ↦ ν i) ≤
      klDiv (μ.map (s ∪ t).restrict) (Measure.pi fun i : ↥(s ∪ t) ↦ ν i) +
        klDiv (μ.map (s ∩ t).restrict) (Measure.pi fun i : ↥(s ∩ t) ↦ ν i) := by
  -- Add the coordinates in `s \ t` to those in `s ∩ t`, and to those in `t`.
  have h₁ := klDiv_map_restrict_union μ ν (Finset.disjoint_sdiff_inter s t).symm
  have h₂ := klDiv_map_restrict_union μ ν (Finset.disjoint_sdiff (s := t) (t := s))
  rw [Finset.union_comm, Finset.sdiff_union_inter] at h₁
  rw [Finset.union_sdiff_self_eq_union, Finset.union_comm] at h₂
  -- The increment is larger in the second case, by data processing from `t` to `s ∩ t`.
  have hg : Measurable (Finset.restrict₂ (π := X) (Finset.inter_subset_right : s ∩ t ⊆ t)) :=
    Finset.measurable_restrict₂ _
  have h₃ := klDiv_map_le (μ.map fun x ↦ (t.restrict x, (s \ t).restrict x))
    ((μ.map t.restrict).prod (Measure.pi fun i : ↥(s \ t) ↦ ν i)) (hg.prodMap measurable_id)
  rw [map_map (hg.prodMap measurable_id)
      (t.measurable_restrict.prodMk (s \ t).measurable_restrict),
    ← map_prod_map _ _ hg measurable_id, map_id, map_map hg t.measurable_restrict,
    Finset.restrict₂_comp_restrict] at h₃
  rw [h₁, h₂, add_right_comm, add_comm (klDiv (μ.map (s ∩ t).restrict) _), add_right_comm]
  gcongr
  exact h₃

/-- **Superadditivity over disjoint sets of coordinates.** For a probability measure `μ` on a
product and probability measures `ν i`, the relative entropies of the marginals of `μ` on finitely
many pairwise disjoint sets `s j` of coordinates, with respect to the products of the `ν i`, have a
sum at most the relative entropy of the marginal on any set `t` that contains the `s j`. -/
theorem sum_klDiv_map_restrict_le_of_pairwiseDisjoint {κ : Type*} [IsProbabilityMeasure μ]
    {J : Finset κ} {s : κ → Finset ι} (hs : (J : Set κ).PairwiseDisjoint s)
    (hst : ∀ j ∈ J, s j ⊆ t) :
    ∑ j ∈ J, klDiv (μ.map (s j).restrict) (Measure.pi fun i : s j ↦ ν i) ≤
      klDiv (μ.map t.restrict) (Measure.pi fun i : t ↦ ν i) := by
  classical
  refine le_trans ?_ (klDiv_map_restrict_mono μ ν (Finset.biUnion_subset.2 hst))
  clear hst
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.coe_insert] at hs
    have hd : Disjoint (s a) (J.biUnion s) := (Finset.disjoint_biUnion_right _ _ _).2 fun j hj ↦
      hs (Set.mem_insert a _) (Set.mem_insert_of_mem a hj) (ne_of_mem_of_not_mem hj ha).symm
    have h := klDiv_map_restrict_add_le μ ν (s a) (J.biUnion s)
    rw [Finset.disjoint_iff_inter_eq_empty.1 hd, klDiv_map_restrict_empty, add_zero] at h
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    grw [ih (hs.subset (Set.subset_insert a _)), h]

/-- **Leave-one-out marginals.** For a probability measure `μ` on a product and finite sets `s ⊆ t`
of coordinates, the relative entropies of the marginals of `μ` on the sets `t \ {i}`, `i ∈ s`, and
on `s` have a sum at most `#s` times that of the marginal on `t`. -/
theorem sum_klDiv_map_restrict_erase_add_le [DecidableEq ι] [IsProbabilityMeasure μ]
    (hst : s ⊆ t) :
    ∑ i ∈ s, klDiv (μ.map (t.erase i).restrict) (Measure.pi fun j : ↥(t.erase i) ↦ ν j) +
        klDiv (μ.map s.restrict) (Measure.pi fun i : s ↦ ν i) ≤
      s.card * klDiv (μ.map t.restrict) (Measure.pi fun i : t ↦ ν i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    -- The sets `t \ {a}` and `insert a s` have union `t` and intersection `s`.
    have h := klDiv_map_restrict_add_le μ ν (t.erase a) (insert a s)
    rw [show t.erase a ∪ insert a s = t by grind, show t.erase a ∩ insert a s = s by grind] at h
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add_one, add_one_mul,
      add_right_comm, add_comm (_ * _)]
    grw [h, add_assoc, add_comm (klDiv (μ.map s.restrict) _),
      ih ((Finset.subset_insert a s).trans hst)]

/-- **Han's inequality for the marginals.** For a probability measure `μ` on a product and a finite
set `t` of coordinates, the relative entropies of the marginals of `μ` on the sets `t \ {i}`,
`i ∈ t`, have a sum at most `#t - 1` times that of the marginal on `t`. For `#t ≤ 1` both sides
are `0`. -/
theorem sum_klDiv_map_restrict_erase_le [DecidableEq ι] [IsProbabilityMeasure μ] (t : Finset ι) :
    ∑ i ∈ t, klDiv (μ.map (t.erase i).restrict) (Measure.pi fun j : ↥(t.erase i) ↦ ν j) ≤
      ((t.card : ℝ≥0∞) - 1) * klDiv (μ.map t.restrict) (Measure.pi fun i : t ↦ ν i) := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have h := sum_klDiv_map_restrict_erase_add_le μ ν (t.erase_subset a)
    rwa [Finset.sum_erase_add _ _ ha, Finset.card_erase_of_mem ha, ENNReal.natCast_sub,
      Nat.cast_one] at h

end MeasureTheory.Measure
