/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy
import TauCeti.InformationTheory.CondExpPartitionEntropy.Independence

/-!
# Equality in subadditivity of partition entropy

Under a probability measure the entropy of the join of two measurable countable labels is at most
the sum of their entropies, `H(a ∨ b) ≤ H(a) + H(b)`
(`TauCeti.countablePartitionEntropy_pair_le_add`), with equality for independent labels
(`TauCeti.countablePartitionEntropy_pair_of_indepFun`). This file proves the converse for labels
of finite entropy: equality forces independence. By the chain rule
`H(a ∨ b) = H(b) + H(a | b)`, equality says that `H(a | b) = H(a)`, which is the equality case of
"conditioning reduces entropy" (`TauCeti.indep_of_condExpCountablePartitionEntropy_eq`). If one of
the two entropies is infinite, both sides are `∞` for all labels, independent or not.

## Main results

* `TauCeti.indepFun_of_countablePartitionEntropy_pair_eq_add`: if `H(a ∨ b) = H(a) + H(b)` for
  measurable countable labels of finite entropy, they are independent.
* `TauCeti.countablePartitionEntropy_pair_eq_add_iff_indepFun`: for such labels,
  `H(a ∨ b) = H(a) + H(b)` exactly when `a` and `b` are independent.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Proposition 4.3, p. 106.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X ι κ : Type*} {mX : MeasurableSpace X} {μ : Measure X} [Countable ι] [Countable κ]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- **Equality in subadditivity.** Under a probability measure (or the zero measure), if two
measurable countable labels of finite entropy satisfy `H(a ∨ b) = H(a) + H(b)`, they are
independent. -/
theorem indepFun_of_countablePartitionEntropy_pair_eq_add [IsZeroOrProbabilityMeasure μ]
    {a : X → ι} {b : X → κ} (ha : Measurable a) (hb : Measurable b)
    (hfa : countablePartitionEntropy μ a ≠ ∞) (hfb : countablePartitionEntropy μ b ≠ ∞)
    (h : countablePartitionEntropy μ (fun x ↦ (a x, b x)) =
      countablePartitionEntropy μ a + countablePartitionEntropy μ b) :
    IndepFun a b μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp [IndepFun_iff]
  -- By the chain rule `H(a | b) = H(a)`, the equality case of "conditioning reduces entropy".
  rw [countablePartitionEntropy_pair_eq_add ha, add_comm, ENNReal.add_left_inj hfb] at h
  rw [IndepFun_iff_Indep]
  refine indep_of_condExpCountablePartitionEntropy_eq hb.comap_le ha hfa ?_
  rwa [condExpCountablePartitionEntropy_comap_eq_conditionalPartitionEntropy hb
    fun i ↦ (ha (measurableSet_singleton i)).nullMeasurableSet]

/-- **Equality in subadditivity.** Under a probability measure (or the zero measure), measurable
countable labels of finite entropy satisfy `H(a ∨ b) = H(a) + H(b)` exactly when they are
independent. -/
theorem countablePartitionEntropy_pair_eq_add_iff_indepFun [IsZeroOrProbabilityMeasure μ]
    {a : X → ι} {b : X → κ} (ha : Measurable a) (hb : Measurable b)
    (hfa : countablePartitionEntropy μ a ≠ ∞) (hfb : countablePartitionEntropy μ b ≠ ∞) :
    countablePartitionEntropy μ (fun x ↦ (a x, b x)) =
        countablePartitionEntropy μ a + countablePartitionEntropy μ b ↔ IndepFun a b μ :=
  ⟨indepFun_of_countablePartitionEntropy_pair_eq_add ha hb hfa hfb,
    countablePartitionEntropy_pair_of_indepFun ha hb⟩

end TauCeti
