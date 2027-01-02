/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import TauCeti.Dynamics.Ergodic.Exact
public import TauCeti.Dynamics.Ergodic.MixingOfOrder
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.Process.Markov.Chain

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.Harmonic
import TauCeti.Probability.MarkovChain.Stationary
import TauCeti.Probability.MarkovChain.TailInvariants

/-!
# Ergodicity and mixing of stationary Markov shifts

Let `κ` be a Markov kernel on a measurable space `S`, with a finite invariant measure `π`. The
one-sided shift of path space `ℕ → S` preserves the law `markovChainLaw π κ` of the chain started
from `π` (`ProbabilityTheory.Kernel.Invariant.measurePreserving_shift_markovChainLaw`). This file
says when the shift is ergodic, and when it is mixing, in terms of `κ` and `π`.

On any measurable space, the shift is ergodic exactly when every measurable closed set of states is
null or conull for `π`. On a countable space this says that every state charged by `π` reaches every
state charged by `π`: the states of mass `0` play no role, and the chain may be periodic. When `π`
charges every state, as an invariant probability of an irreducible chain does, the shift is ergodic
exactly when `κ` is irreducible. It is then mixing exactly when `κ` is also aperiodic, and in this
case it is exact, so mixing of every order.

## Main statements

In the namespace `ProbabilityTheory.Kernel.Invariant`, for `π` a finite invariant measure of `κ`:

* `ae_eq_integral_markovChainLaw_dirac_of_measurable_invariants`: an integrable shift-invariant
  function `f` of the path is a function of the initial state: almost surely `f ω` is the
  expectation of `f` for the chain started at `ω 0`.
* `ergodic_shift_markovChainLaw_iff_forall_isClosedSet`: the shift is ergodic exactly when every
  measurable closed set of states is null or conull.
* `ergodic_shift_markovChainLaw_iff_forall_reaches`: on a countable space, the shift is ergodic
  exactly when every state of nonzero mass reaches every state of nonzero mass.
* `ergodic_shift_markovChainLaw`: the shift is ergodic when `κ` is irreducible.
* `ergodic_shift_markovChainLaw_iff_isIrreducible`: if `π` charges every state, the shift is ergodic
  exactly when `κ` is irreducible.
* `isExact_shift_markovChainLaw`: the shift is exact when `κ` is irreducible and aperiodic.
* `isMixingOfOrder_shift_markovChainLaw_iff`: if `π` is a probability that charges every state, then
  for every `k ≠ 0` the shift is mixing of order `k` exactly when `κ` is irreducible and aperiodic.
  The case `k = 1` is strong mixing.

## Implementation notes

An invariant function `f` is almost surely the limit of `h (ω n)`, where `h x` is the expectation of
`f` for the chain started at `x`, by Lévy's upward theorem
(`ProbabilityTheory.Kernel.ae_tendsto_integral_markovChainLaw_of_measurable_invariants`). For the
stationary chain the joint law of `h (ω n)` and `f ω` does not depend on `n`, so `h (ω 0) = f ω`
almost surely.

## References

* O. Sarig, *Lecture notes on ergodic theory*, 2023, Corollary 1.1, p. 14, for a finite state
  space.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/Probability/MarkovChain/ErgodicShift.lean`, declarations
`ProbabilityTheory.Kernel.Invariant.ae_eq_integral_markovChainLaw_dirac_of_comp_shift_ae_eq`,
`ProbabilityTheory.Kernel.Invariant.ergodic_shift_markovChainLaw_iff_forall_isClosedSet` and
`ProbabilityTheory.Kernel.Invariant.ergodic_shift_markovChainLaw_iff_forall_reaches`. Here the first
is stated for functions that are measurable for the shift-invariant σ-algebra, and proved from the
convergence theorem for these functions instead of Lévy's theorem in `L¹`. The statements on
irreducible kernels, exactness and mixing are new.
-/

public section

open Filter MeasureTheory TauCeti TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}

/-! ### Ergodicity -/

section Ergodic

variable [IsFiniteMeasure π]

/-- **The invariant functions of a stationary Markov chain are functions of the initial state.** Let
`f` be a function on path space that is measurable for the shift-invariant σ-algebra and integrable
for the chain started from a finite invariant measure `π`. Then for almost every path `ω`, `f ω` is
the expectation of `f` for the chain started at `ω 0`. -/
theorem Invariant.ae_eq_integral_markovChainLaw_dirac_of_measurable_invariants
    (hπ : κ.Invariant π) {f : (ℕ → S) → ℝ}
    (hf : Measurable[MeasurableSpace.invariants (shift S)] f)
    (hfi : Integrable f (markovChainLaw π κ)) :
    f =ᵐ[markovChainLaw π κ] fun ω ↦ ∫ ω', f ω' ∂markovChainLaw (Measure.dirac (ω 0)) κ := by
  set P := markovChainLaw π κ
  set h : (ℕ → S) → ℝ := fun ω ↦ ∫ ω', f ω' ∂markovChainLaw (Measure.dirac (ω 0)) κ
  have hT (n : ℕ) : MeasurePreserving (shift S)^[n] P P :=
    hπ.measurePreserving_shift_markovChainLaw.iterate n
  have hfm : Measurable f := hf.mono (MeasurableSpace.invariants_le _) le_rfl
  have hfn (n : ℕ) : f ∘ (shift S)^[n] = f :=
    Function.iterate_invariant (MeasurableSpace.comp_eq_of_measurable_invariants hf) n
  have hhm : StronglyMeasurable h := by
    simp only [h, ← markovChainKernel_apply]
    exact hfm.stronglyMeasurable.integral_kernel.comp_measurable (measurable_pi_apply 0)
  have hlim : TendstoInMeasure P (fun n ↦ h ∘ (shift S)^[n]) atTop f := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (hhm.comp_measurable (hT n).measurable).aestronglyMeasurable) ?_
    simpa [h] using ae_tendsto_integral_markovChainLaw_of_measurable_invariants hf π hfi
  -- The chain is stationary, so the distance in measure from `h ∘ (shift S)^[n]` to `f` does not
  -- depend on `n`.
  have hconst : TendstoInMeasure P (fun _ : ℕ ↦ h) atTop f := fun ε hε ↦ by
    refine (hlim ε hε).congr fun n ↦ ?_
    have hpre : {ω | ε ≤ edist ((h ∘ (shift S)^[n]) ω) (f ω)} =
        (shift S)^[n] ⁻¹' {ω | ε ≤ edist (h ω) (f ω)} := by
      ext ω
      simp [← congrFun (hfn n) ω]
    rw [hpre, (hT n).measure_preimage
      (measurableSet_le measurable_const (hhm.measurable.edist hfm)).nullMeasurableSet]
  exact tendstoInMeasure_ae_unique hconst (tendstoInMeasure_of_tendsto_ae
    (fun _ ↦ hhm.aestronglyMeasurable) (ae_of_all _ fun _ ↦ tendsto_const_nhds))

/-- **Ergodicity of a stationary Markov shift, on any measurable space.** For a Markov kernel with a
finite invariant measure `π`, the shift is ergodic for the law of the chain started from `π` exactly
when every measurable closed set of states is null or conull for `π`. -/
theorem Invariant.ergodic_shift_markovChainLaw_iff_forall_isClosedSet (hπ : κ.Invariant π) :
    Ergodic (shift S) (markovChainLaw π κ) ↔
      ∀ s, MeasurableSet s → κ.IsClosedSet s → π s = 0 ∨ π sᶜ = 0 := by
  have hP0 : MeasurePreserving (fun ω : ℕ → S ↦ ω 0) (markovChainLaw π κ) π :=
    ⟨measurable_pi_apply 0, markovChainLaw_map_eval_zero π κ⟩
  refine ⟨fun herg s hs hcl ↦ ?_, fun H ↦ ?_⟩
  · -- Almost every path that starts in `s` is in `s` at time `1`.
    have hE : (fun ω : ℕ → S ↦ ω 0) ⁻¹' s ≤ᵐ[markovChainLaw π κ]
        shift S ⁻¹' ((fun ω ↦ ω 0) ⁻¹' s) := by
      refine ae_subset.2 ((Measure.markovChainLaw_inter_preimage_eval_add π κ 0 1
        (Filtration.adapted_piLE 0 hs) hs.compl).trans ?_)
      rw [pow_one]
      exact setLIntegral_eq_zero (hP0.measurable hs) fun ω hω ↦ (isClosedSet_def κ s).1 hcl _ hω
    have h := herg.ae_empty_or_univ_of_ae_le_preimage (hP0.measurable hs).nullMeasurableSet hE
    rw [← hP0.measure_preimage hs.nullMeasurableSet,
      ← hP0.measure_preimage hs.compl.nullMeasurableSet]
    simpa using h
  · refine .of_preimage_eq hπ.measurePreserving_shift_markovChainLaw fun A hA hAs ↦ ?_
    have hAinv : MeasurableSet[MeasurableSpace.invariants (shift S)] A :=
      MeasurableSpace.measurableSet_invariants.2 ⟨hA, hAs⟩
    -- The invariant event `A` is almost surely the event that the chain starts in the closed set
    -- of the states from which `A` has probability `1`.
    set u : S → ℝ := fun x ↦ (markovChainLaw (Measure.dirac x) κ).real A
    have hum : Measurable u := measurable_measureReal_markovChainLaw_dirac hA
    have hu : κ.IsHarmonic u := isHarmonic_measureReal_of_measurableSet_invariants hAinv
    have hAu : ∀ᵐ ω ∂markovChainLaw π κ, ω ∈ A ↔ u (ω 0) = 1 := by
      filter_upwards [hπ.ae_eq_integral_markovChainLaw_dirac_of_measurable_invariants
        (measurable_const.indicator hAinv) ((integrable_const 1).indicator hA)] with ω hω
      rw [← Set.indicator_eq_one_iff_mem ℝ, Pi.one_def, hω, ← Pi.one_def,
        integral_indicator_one hA]
    have hcl : κ.IsClosedSet (u ⁻¹' {1}) := (isClosedSet_def _ _).2 fun x hx ↦ by
      have hui : Integrable u (κ x) := .of_mem_Icc 0 1 hum.aemeasurable
        (ae_of_all _ fun y ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      have hint : ∫ y, u y ∂κ x = ∫ _, (1 : ℝ) ∂κ x := by
        simpa using (isHarmonic_iff.1 hu x).symm.trans hx
      exact (integral_eq_iff_of_ae_le hui (integrable_const 1)
        (ae_of_all _ fun y ↦ measureReal_le_one)).1 hint
    rw [eventuallyEmptyOrUniv_iff]
    rcases H _ (hum (measurableSet_singleton 1)) hcl with h | h
    · right
      filter_upwards [hAu, hP0.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 h)]
        with ω hω hωs using mt hω.1 hωs
    · left
      filter_upwards [hAu, hP0.quasiMeasurePreserving.ae (mem_ae_iff.2 h)]
        with ω hω hωs using hω.2 hωs

variable [MeasurableSingletonClass S]

/-- **Ergodicity of a stationary Markov shift on a countable space.** For a Markov kernel on a
countable space with measurable singletons, with a finite invariant measure `π`, the shift is
ergodic for the law of the chain started from `π` exactly when every state of nonzero mass reaches
every state of nonzero mass. -/
theorem Invariant.ergodic_shift_markovChainLaw_iff_forall_reaches [Countable S]
    (hπ : κ.Invariant π) :
    Ergodic (shift S) (markovChainLaw π κ) ↔
      ∀ x y, π {x} ≠ 0 → π {y} ≠ 0 → κ.Reaches x y := by
  rw [hπ.ergodic_shift_markovChainLaw_iff_forall_isClosedSet]
  refine ⟨fun H x y hx hy ↦ ?_, fun H s hs hcl ↦ ?_⟩
  · -- The states that `x` reaches form a closed set, which contains `x`.
    have hcl : κ.IsClosedSet {z | κ.Reaches x z} :=
      isClosedSet_iff_forall_reaches_mem.2 fun _ hz _ hzw ↦ hz.trans hzw
    have h := (H _ (Set.to_countable _).measurableSet hcl).resolve_left fun h ↦
      hx (measure_mono_null (Set.singleton_subset_iff.2 (Reaches.refl x)) h)
    exact ae_iff_of_countable.1 (mem_ae_iff.2 h) y hy
  · by_cases hxs : ∃ x ∈ s, π {x} ≠ 0
    · obtain ⟨x, hxs, hx⟩ := hxs
      exact .inr (mem_ae_iff.1 (ae_iff_of_countable.2 fun y hy ↦
        hcl.mem_of_reaches hs hxs (H x y hx hy)))
    · exact .inl (measure_eq_zero_iff_ae_notMem.2 (ae_iff_of_countable.2 fun x hx hxs' ↦
        hxs ⟨x, hxs', hx⟩))

/-- **The stationary shift of an irreducible chain is ergodic.** Let `κ` be irreducible with respect
to the counting measure, with a finite invariant measure `π`. Then the shift is ergodic for the law
of the chain started from `π`.

Aperiodicity is not needed. Irreducibility is: for the identity kernel on two states and `π`
uniform, the event that the path starts at the first state is shift-invariant up to a null set, of
probability `1 / 2`. -/
theorem Invariant.ergodic_shift_markovChainLaw [IsIrreducible Measure.count κ]
    (hπ : κ.Invariant π) : Ergodic (shift S) (markovChainLaw π κ) := by
  have := countable_of_isIrreducible_count (κ := κ)
  exact hπ.ergodic_shift_markovChainLaw_iff_forall_reaches.2 fun x y _ _ ↦
    isIrreducible_count_iff_forall_reaches.1 ‹_› x y

/-- **Ergodicity of a stationary Markov shift is irreducibility.** Let `π` be a finite invariant
measure of `κ` that charges every state, which forces the state space to be countable. Then the
shift is ergodic for the law of the chain started from `π` exactly when `κ` is irreducible with
respect to the counting measure.

The chain on two states that jumps to the first state and stays there shows that `π` has to charge
every state: its invariant probability is the point mass at the first state, for which the shift is
ergodic, and the first state does not reach the second. -/
theorem Invariant.ergodic_shift_markovChainLaw_iff_isIrreducible (hπ : κ.Invariant π)
    (hpos : ∀ x, π {x} ≠ 0) :
    Ergodic (shift S) (markovChainLaw π κ) ↔ IsIrreducible Measure.count κ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ hπ.ergodic_shift_markovChainLaw⟩
  have : Countable S := Set.countable_univ_iff.1 <|
    (Measure.countable_meas_pos_of_disjoint_iUnion (μ := π) (As := fun x : S ↦ {x})
      measurableSet_singleton fun _ _ hxy ↦ Set.disjoint_singleton.2 hxy).mono
      fun x _ ↦ pos_iff_ne_zero.2 (hpos x)
  exact isIrreducible_count_iff_forall_reaches.2 fun x y ↦
    hπ.ergodic_shift_markovChainLaw_iff_forall_reaches.1 h x y (hpos x) (hpos y)

end Ergodic

/-! ### Exactness and mixing -/

section Mixing

variable [MeasurableSingletonClass S]

/-- **The stationary shift of an irreducible aperiodic chain is exact.** Let `κ` be irreducible with
respect to the counting measure and aperiodic, with a finite invariant measure `π`. Then every tail
event is null or conull for the chain started from `π`. In particular, when `π` is a probability,
the shift is mixing of every order (`TauCeti.IsExact.isMixingOfOrder`). -/
theorem Invariant.isExact_shift_markovChainLaw [IsFiniteMeasure π] [IsIrreducible Measure.count κ]
    (hπ : κ.Invariant π) (hκ : κ.IsAperiodic) : IsExact (shift S) (markovChainLaw π κ) := by
  refine ⟨hπ.measurePreserving_shift_markovChainLaw, fun A hA ↦ ?_⟩
  rw [← pathTail_eq_iInf_comap_shift_iterate] at hA
  rcases eq_or_ne π 0 with rfl | hπ0
  · simp [Measure.markovChainLaw_eq_comp]
  have : NeZero π := ⟨hπ0⟩
  -- The laws after `m` and `m + 1` steps both converge to the normalization of `π`.
  have hmerge (y : S) :
      Tendsto (fun m ↦ tvDist ((κ ^ m) y) ((κ ^ (m + 1)) y)) atTop (𝓝 0) := by
    set ρ := (π Set.univ)⁻¹ • π
    have hρ : Tendsto (fun m ↦ tvDist ((κ ^ m) y) ρ) atTop (𝓝 0) := by
      simpa only [Measure.dirac_bind (Kernel.measurable _)] using
        (hπ.smul _ : κ.Invariant ρ).tendsto_tvDist_pow_comp hκ (Measure.dirac y)
    refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun m ↦ tvDist_triangle _ ρ _) ?_
    simpa [tvDist_comm ρ] using hρ.add (hρ.comp (tendsto_add_atTop_nat 1))
  -- So `A` agrees almost surely with an invariant event, and the shift is ergodic.
  obtain ⟨B, hB, hAB⟩ := exists_measurableSet_invariants_ae_eq_of_tendsto_tvDist hmerge hA
  obtain ⟨hBm, hBs⟩ := MeasurableSpace.measurableSet_invariants.1 hB
  rw [measure_congr (hAB π), measure_congr (hAB π).compl]
  exact hπ.ergodic_shift_markovChainLaw.measure_self_or_compl_eq_zero hBm.nullMeasurableSet
    (.of_eq hBs)

/-- **Mixing of a stationary Markov shift is irreducibility and aperiodicity.** Let `π` be an
invariant probability of `κ` (or `π = 0` on the empty state space) that charges every state, which
forces the state space to be countable. For `k ≠ 0`, the shift is mixing of order `k` for the law of
the chain started from `π` exactly when `κ` is irreducible with respect to the counting measure and
aperiodic. The case `k = 1` is strong mixing (`TauCeti.isMixingOfOrder_one_iff_tendsto`), and every
measure-preserving map is mixing of order `0`. -/
theorem Invariant.isMixingOfOrder_shift_markovChainLaw_iff [IsZeroOrProbabilityMeasure π]
    (hπ : κ.Invariant π) (hpos : ∀ x, π {x} ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    IsMixingOfOrder (shift S) (markovChainLaw π κ) k ↔
      IsIrreducible Measure.count κ ∧ κ.IsAperiodic := by
  rcases eq_zero_or_isProbabilityMeasure π with rfl | _
  · -- The state space is empty.
    have : IsEmpty S := ⟨fun x ↦ hpos x rfl⟩
    have hirr : IsIrreducible Measure.count κ :=
      isIrreducible_count_iff_forall_reaches.2 isEmptyElim
    simpa [Measure.markovChainLaw_eq_comp, hirr, isAperiodic_iff] using
      IsMixingOfOrder.zero_measure measurable_shift k
  refine ⟨fun h ↦ ?_, fun ⟨_, hκ⟩ ↦ (hπ.isExact_shift_markovChainLaw hκ).isMixingOfOrder k⟩
  have hmix := (isMixingOfOrder_one_iff_tendsto.1 (h.mono (Nat.one_le_iff_ne_zero.2 hk))).2
  have hP0 : MeasurePreserving (fun ω : ℕ → S ↦ ω 0) (markovChainLaw π κ) π :=
    ⟨measurable_pi_apply 0, markovChainLaw_map_eval_zero π κ⟩
  -- The probability that the path is at `x` at time `0` and at `y` at time `n` converges to
  -- `π {x} * π {y}`, which is positive. So `κ ^ n` charges `y` from `x` for every large `n`.
  have hev (x y : S) : ∀ᶠ n in atTop, 0 < (κ ^ n) x {y} := by
    have hlim := hmix (hP0.measurable (measurableSet_singleton x))
      (hP0.measurable (measurableSet_singleton y))
    rw [hP0.measureReal_preimage (measurableSet_singleton x).nullMeasurableSet,
      hP0.measureReal_preimage (measurableSet_singleton y).nullMeasurableSet] at hlim
    filter_upwards [hlim.eventually_const_lt (mul_pos
      (ENNReal.toReal_pos (hpos x) (measure_ne_top π _))
      (ENNReal.toReal_pos (hpos y) (measure_ne_top π _)))] with n hn
    have h := Measure.markovChainLaw_inter_preimage_eval_add_of_const π κ (n := 0) (k := n) (a := x)
      (Filtration.adapted_piLE 0 (measurableSet_singleton x)) (fun _ hω ↦ hω)
      (measurableSet_singleton y)
    refine pos_iff_ne_zero.2 fun h0 ↦ hn.ne' ?_
    rw [h0, mul_zero] at h
    simpa [measureReal_def, ← Set.preimage_comp, Function.comp_def] using congrArg ENNReal.toReal h
  refine ⟨isIrreducible_count_iff_forall_reaches.2 fun x y ↦ ?_, isAperiodic_iff.2 fun x ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (hev x y).exists
    exact (reaches_def x y).2 ⟨n, hn⟩
  · -- The period divides two consecutive return times.
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev x x)
    have hdvd (n : ℕ) (hn : N ≤ n) : κ.period x ∣ n + 1 :=
      period_dvd_of_mem_returnLengths (mem_returnLengths.2 ⟨n.succ_pos, hN _ (hn.trans n.le_succ)⟩)
    exact Nat.dvd_one.1 ((Nat.dvd_add_right (hdvd N le_rfl)).1 (hdvd (N + 1) N.le_succ))

end Mixing

end ProbabilityTheory.Kernel
