/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Probability.MarkovChain.Stationary
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Generator
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Shift
import TauCeti.InformationTheory.ConditionalLabelEntropy.ChainRule
import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import TauCeti.InformationTheory.PartitionEntropy.RestrictLabel
import TauCeti.Probability.MarkovChain.ConditionalEntropy

/-!
# Entropy of a stationary Markov shift

Let `κ` be a Markov kernel on a countable state space `S` with an invariant probability measure
`π`. The Kolmogorov–Sinai entropy of the stationary one-sided Markov shift is the stationary mean of
the transition entropies, `∑ i, π_i H(κ_i)`, with values in `[0, ∞]`. The entropy of `π` may be
infinite.

Given the initial state, the next `n` states have conditional entropy `n * ∑ i, π_i H(κ_i)`, so the
first `n + 1` states have entropy `H(π) + n * ∑ i, π_i H(κ_i)`. If `H(π) < ∞`, the rate of the
coordinate-zero label is therefore `∑ i, π_i H(κ_i)`. If `H(π) = ∞`, this rate is `∞`, while the
entropy of the shift can be finite: it is `0` for the identity kernel. The upper bound for the
entropy of the shift therefore conditions the itineraries on the initial state
(`TauCeti.measureEntropy_le_of_generator`), and the lower bound uses the labels that keep a finite
set of states and lump the others.

## Main results

* `TauCeti.conditionalPartitionEntropy_markovChainLaw_prefix`,
  `TauCeti.countablePartitionEntropy_markovChainLaw_prefix`: the conditional entropy of a prefix
  given the initial state, and its entropy.
* `TauCeti.partitionEntropyRate_markovShift`: the rate of the coordinate-zero label, when
  `H(π) < ∞`.
* `TauCeti.measureEntropy_markovShift`: the entropy of the stationary Markov shift.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Proposition 4.8, p. 114 (for a finite state
  space).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Theorem 4.2.4 (the rate of the coordinate-zero label).

## Provenance

The rate for a countable state space and a stationary law of finite entropy is stated in LMLExplore
(https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/InformationTheory/ShannonEntropy/Rate.lean`, declaration
`InformationTheory.entropyRate_markovChainLaw_eq_lintegral`. The proofs here are different.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Set
open scoped ENNReal Function

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
  {π : Measure S} {κ : Kernel S S} [IsMarkovKernel κ]

section FiniteMeasure

variable [IsFiniteMeasure π]

/-- Under a stationary Markov law, the conditional entropy of a label of a state given the states
before it is the stationary mean of the entropies of the label under the transition laws. -/
private theorem conditionalPartitionEntropy_label_markovChainLaw {ι : Type*} (hπ : κ.Invariant π)
    (ξ : S → ι) (n : ℕ) :
    conditionalPartitionEntropy (markovChainLaw π κ) (fun x ↦ ξ (x (n + 1)))
        (fun x (i : Fin (n + 1)) ↦ x i.val) =
      ∫⁻ s, countablePartitionEntropy (κ s) ξ ∂π := by
  let : MeasurableSpace ι := ⊤
  have hprefix : Measurable[Filtration.piLE n] fun (x : ℕ → S) (i : Fin (n + 1)) ↦ x i.val := by
    let := (Filtration.piLE n : MeasurableSpace (ℕ → S))
    exact measurable_pi_iff.2 fun i ↦
      Filtration.adapted_piLE.measurable_le (Nat.lt_succ_iff.1 i.isLt)
  rw [Measure.conditionalPartitionEntropy_comp_eval_add_markovChainLaw π κ 1
    (f := fun w ↦ w (Fin.last n)) (fun w ↦ hprefix (measurableSet_singleton w)) (fun _ ↦ rfl)
    (measurable_of_countable ξ), pow_one,
    ← lintegral_map (measurable_of_countable fun s ↦ countablePartitionEntropy (κ s) ξ)
      (measurable_pi_apply n), hπ.markovChainLaw_map_eval_of_stationary n]

/-- Under a stationary Markov law of finite mass, the conditional entropy of a nonempty prefix given
the initial state is the number of transitions times the stationary mean transition entropy. -/
theorem conditionalPartitionEntropy_markovChainLaw_prefix (hπ : κ.Invariant π) (n : ℕ) :
    conditionalPartitionEntropy (markovChainLaw π κ) (fun x (i : Fin (n + 1)) ↦ x i.val)
        (fun x ↦ x 0) =
      n * ∫⁻ s, countablePartitionEntropy (κ s) id ∂π := by
  have h0 : Measurable fun x : ℕ → S ↦ x 0 := measurable_pi_apply 0
  have hp (n : ℕ) : Measurable fun (x : ℕ → S) (i : Fin (n + 1)) ↦ x i.val := by fun_prop
  rcases isEmpty_or_nonempty S with _ | _
  · simp [conditionalPartitionEntropy_def, Measure.eq_zero_of_isEmpty π]
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, ← nonpos_iff_eq_zero,
      ← conditionalPartitionEntropy_self (markovChainLaw π κ) fun x ↦ x 0]
    refine (le_of_eq ?_).trans (conditionalPartitionEntropy_comp_le _ (Function.const (Fin 1)) h0)
    congr 1
    funext x i
    fin_cases i
    rfl
  | succ n ih =>
    have hlast : Measurable fun x : ℕ → S ↦ x (n + 1) := measurable_pi_apply (n + 1)
    -- The longer prefix is the pair of the shorter one and the next state.
    let e : (Fin (n + 1) → S) × S → Fin (n + 2) → S := fun p ↦ Fin.snoc p.1 p.2
    have he : Function.Injective e :=
      (Fin.snocEquiv fun _ : Fin (n + 2) ↦ S).injective.comp Prod.swap_injective
    have hsucc : (fun (x : ℕ → S) (i : Fin (n + 2)) ↦ x i.val) =
        fun x ↦ e ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1)) :=
      funext fun x ↦ (Fin.snoc_init_self fun i : Fin (n + 2) ↦ x i.val).symm
    -- The initial state is a function of the prefix.
    have h0p : (fun x : ℕ → S ↦ (x 0, fun i : Fin (n + 1) ↦ x i.val)) =
        (fun w : Fin (n + 1) → S ↦ (w 0, w)) ∘ fun x i ↦ x i.val := rfl
    rw [hsucc, conditionalPartitionEntropy_comp_left_of_injective _ _ fun _ ↦ he,
      ← conditionalLabelEntropy_eq_conditionalPartitionEntropy ((hp n).prodMk hlast) h0,
      conditionalLabelEntropy_pair_eq_add (hp n).aemeasurable hlast.aemeasurable h0.aemeasurable,
      conditionalLabelEntropy_eq_conditionalPartitionEntropy (hp n) h0,
      conditionalLabelEntropy_eq_conditionalPartitionEntropy hlast (h0.prodMk (hp n)), ih, h0p,
      conditionalPartitionEntropy_comp_right_of_injective _ _ fun _ _ h ↦ congrArg Prod.snd h,
      Nat.cast_succ, add_mul, one_mul]
    congr 1
    exact conditionalPartitionEntropy_label_markovChainLaw hπ id n

end FiniteMeasure

variable [IsProbabilityMeasure π]

/-- The entropy of a nonempty prefix is the base entropy plus the number of transitions times
the stationary mean transition entropy. -/
theorem countablePartitionEntropy_markovChainLaw_prefix (hπ : κ.Invariant π) (n : ℕ) :
    countablePartitionEntropy (markovChainLaw π κ) (fun x (i : Fin (n + 1)) ↦ x i.val) =
      countablePartitionEntropy π id + n * ∫⁻ s, countablePartitionEntropy (κ s) id ∂π := by
  have hm : MeasurePreserving (fun x : ℕ → S ↦ x 0) (markovChainLaw π κ) π :=
    ⟨measurable_pi_apply 0, markovChainLaw_map_eval_zero _ _⟩
  have hp : Measurable fun (x : ℕ → S) (i : Fin (n + 1)) ↦ x i.val := by fun_prop
  have hH := countablePartitionEntropy_comp_of_measurePreserving hm measurable_id
  rw [Function.id_comp] at hH
  rw [← conditionalPartitionEntropy_markovChainLaw_prefix hπ, ← hH,
    ← countablePartitionEntropy_pair_eq_add hp]
  exact (countablePartitionEntropy_comp_of_injective _
    (e := fun w : Fin (n + 1) → S ↦ (w, w 0)) fun _ _ h ↦ congrArg Prod.fst h).symm

/-- Under a stationary Markov law, extending a nonempty prefix by one coordinate adds the
stationary mean of the transition entropy. -/
theorem countablePartitionEntropy_markovChainLaw_prefix_succ (hπ : κ.Invariant π) (n : ℕ) :
    countablePartitionEntropy (markovChainLaw π κ) (fun x (i : Fin (n + 2)) ↦ x i.val) =
      countablePartitionEntropy (markovChainLaw π κ) (fun x (i : Fin (n + 1)) ↦ x i.val) +
        ∫⁻ s, countablePartitionEntropy (κ s) id ∂π := by
  rw [countablePartitionEntropy_markovChainLaw_prefix hπ (n + 1),
    countablePartitionEntropy_markovChainLaw_prefix hπ, Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- The rate of a countable label of the state at time zero is at least the stationary mean of the
entropies of the label under the transition laws. -/
private theorem lintegral_le_partitionEntropyRate_markovShift {ι : Type*} [Countable ι]
    (hπ : κ.Invariant π) (ξ : S → ι) :
    ∫⁻ s, countablePartitionEntropy (κ s) ξ ∂π ≤
      partitionEntropyRate (markovChainLaw π κ) (shift S) (fun x : ℕ → S ↦ ξ (x 0)) := by
  let : MeasurableSpace ι := ⊤
  set ρ := markovChainLaw π κ
  set a := fun x : ℕ → S ↦ ξ (x 0)
  set B := ∫⁻ s, countablePartitionEntropy (κ s) ξ ∂π
  have hT : MeasurePreserving (shift S) ρ ρ := hπ.measurePreserving_shift_markovChainLaw
  have ha : Measurable a := (measurable_of_countable ξ).comp (measurable_pi_apply 0)
  have hb := measurable_iteratedPartitionLabel hT.measurable ha
  have hle (n : ℕ) :
      n * B ≤ countablePartitionEntropy ρ (iteratedPartitionLabel (shift S) a n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      -- Shift by one step, and split off the last observation.
      have hsplit : iteratedPartitionLabel (shift S) a (n + 1) ∘ shift S =
          Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ι) ∘
            fun x ↦ (ξ (x (n + 1)), iteratedPartitionLabel (shift S) a n (shift S x)) := by
        funext x i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [a]
      -- The earlier observations are a function of the states at times `0, …, n`.
      have hpast : (fun x ↦ iteratedPartitionLabel (shift S) a n (shift S x)) =
          (fun (w : Fin (n + 1) → S) (i : Fin n) ↦ ξ (w i.succ)) ∘ fun x i ↦ x i.val := by
        funext x i
        simp [a]
      have hξ : Measurable fun x : ℕ → S ↦ ξ (x (n + 1)) :=
        (measurable_of_countable ξ).comp (measurable_pi_apply (n + 1))
      rw [← countablePartitionEntropy_comp_of_measurePreserving hT (hb (n + 1)), hsplit,
        countablePartitionEntropy_comp_of_injective _ (Equiv.injective _),
        countablePartitionEntropy_pair_eq_add hξ, Nat.cast_succ, add_mul, one_mul]
      refine add_le_add (ih.trans_eq
        (countablePartitionEntropy_comp_of_measurePreserving hT (hb n)).symm) ?_
      rw [hpast]
      exact (conditionalPartitionEntropy_label_markovChainLaw hπ ξ n).symm.trans_le
        (conditionalPartitionEntropy_le_comp _ (by fun_prop) _)
  refine le_partitionEntropyRate_iff.2 fun n hn ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hn.ne')) (.inl (ENNReal.natCast_ne_top n)),
    mul_comm]
  exact hle n

/-- The Kolmogorov–Sinai entropy of a stationary Markov shift is at most the stationary mean of the
transition entropies. -/
private theorem measureEntropy_markovShift_le (hπ : κ.Invariant π) :
    measureEntropy (markovChainLaw π κ) (shift S) ≤
      ∫⁻ s, countablePartitionEntropy (κ s) id ∂π := by
  have h0 : Measurable fun x : ℕ → S ↦ x 0 := measurable_pi_apply 0
  have hgen : (⨆ k : ℕ, MeasurableSpace.comap (fun x : ℕ → S ↦ (shift S)^[k] x 0) inferInstance) =
      (inferInstance : MeasurableSpace (ℕ → S)) := by
    simp only [shift_iterate_apply, zero_add, MeasurableSpace.pi]
  refine measureEntropy_le_of_generator hπ.measurePreserving_shift_markovChainLaw h0
    (fun s hs ↦ ⟨s, hgen ▸ hs, Eventually.of_forall fun _ ↦ Iff.rfl⟩) h0 ENNReal.zero_ne_top
    fun n hn ↦ ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
  rw [iteratedPartitionLabel_shift_eval_zero, conditionalPartitionEntropy_markovChainLaw_prefix hπ,
    zero_add]
  gcongr
  exact n.le_succ

/-- The stationary mean of the transition entropies is at most the Kolmogorov–Sinai entropy of a
stationary Markov shift. -/
private theorem le_measureEntropy_markovShift (hπ : κ.Invariant π) :
    ∫⁻ s, countablePartitionEntropy (κ s) id ∂π ≤
      measureEntropy (markovChainLaw π κ) (shift S) := by
  -- The mean is the supremum over the finite sets `t` of states of the contributions of the
  -- transitions into `t`, and these are at most the mean for the label `ξ` that lumps `tᶜ`.
  simp only [countablePartitionEntropy_def]
  rw [lintegral_tsum fun _ ↦ (measurable_of_countable _).aemeasurable, tsum_eq_iSup_sum]
  refine iSup_le fun t ↦ ?_
  rw [← lintegral_finsetSum _ fun _ _ ↦ measurable_of_countable _]
  set ξ := restrictLabel (id : S → S) (id ⁻¹' t)
  have h0 : MeasurePreserving (fun x : ℕ → S ↦ x 0) (markovChainLaw π κ) π :=
    ⟨measurable_pi_apply 0, markovChainLaw_map_eval_zero _ _⟩
  calc _ ≤ ∫⁻ s, countablePartitionEntropy (κ s) ξ ∂π := lintegral_mono fun s ↦
        sum_ofReal_negMulLog_le_countablePartitionEntropy_restrictLabel (κ s) id t
    _ ≤ partitionEntropyRate (markovChainLaw π κ) (shift S) (fun x : ℕ → S ↦ ξ (x 0)) :=
      lintegral_le_partitionEntropyRate_markovShift hπ ξ
    _ ≤ _ := partitionEntropyRate_le_measureEntropy_of_countable _
      ((measurable_of_countable ξ).comp h0.measurable) <| by
        rw [← Function.comp_def, countablePartitionEntropy_comp_of_measurePreserving h0
          (measurable_of_countable ξ)]
        exact countablePartitionEntropy_restrictLabel_preimage_ne_top π id t

/-- The coordinate-zero label of a stationary Markov shift on a countable state space has rate equal
to the stationary average transition entropy, if the stationary law has finite entropy. If it has
infinite entropy, this rate is `∞`, whatever the transition entropies. -/
theorem partitionEntropyRate_markovShift (hπ : κ.Invariant π)
    (hfin : countablePartitionEntropy π id ≠ ∞) :
    partitionEntropyRate (markovChainLaw π κ) (shift S) (fun x : ℕ → S ↦ x 0) =
      ∫⁻ s, countablePartitionEntropy (κ s) id ∂π := by
  refine le_antisymm (partitionEntropyRate_le_of_forall_le_add hfin fun n hn ↦ ?_)
    (lintegral_le_partitionEntropyRate_markovShift hπ id)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
  rw [iteratedPartitionLabel_shift_eval_zero, countablePartitionEntropy_markovChainLaw_prefix hπ]
  gcongr
  exact n.le_succ

/-- **Stationary Markov shift entropy.** The entropy of a stationary one-sided Markov chain on
a countable state space is the entropy of its transition probabilities averaged under the stationary
law, in `[0, ∞]`. The stationary law may have infinite entropy. Terms with zero state or transition
mass contribute zero. -/
theorem measureEntropy_markovShift (hπ : κ.Invariant π) :
    measureEntropy (markovChainLaw π κ) (shift S) =
      ∑' i, π {i} * ∑' j, ENNReal.ofReal (Real.negMulLog ((κ i).real {j})) := by
  rw [(measureEntropy_markovShift_le hπ).antisymm (le_measureEntropy_markovShift hπ),
    lintegral_countable']
  simp only [countablePartitionEntropy_def, preimage_id]
  exact tsum_congr fun _ ↦ mul_comm _ _

end TauCeti
