module

public import QFixLean.Basic.FiniteSearch
public import QFixLean.PiOverThree.BitOracle
public import QFixLean.Examples.FixedPointResources
public import QFixLean.Examples.FixedPointReduction
public import QFixLean.Examples.PiOverThreeRecursion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Head-to-head formalization: Standard Grover vs. π/3 vs. 2014 fixed-point search

Using the shared `FixedPoint.QueryConstruction` bit-flip oracle model and
`FiniteSearch` Boolean database interface, this module establishes three
machine-checked comparisons:

1. **Equal-query over-rotation on `(3/5, 4/5)` (`λ = 9/25 ≥ λ₀ = 1/4`, `Q = 4`)**:
   Standard Grover (`α = β = π`) rises to `(117/125)² ≈ 0.876` after 1 step
   (`Q = 2`), then over-rotates at step 2 (`Q = 4`) to `(237/3125)² < 0.006`,
   far below the initial `9/25`. At the exact same `Q = 4` bit-flip query budget,
   the 2014 fixed-point circuit guarantees `successWeight ≥ 3/4` with clean ancilla.
2. **2-qubit (`Fin 4`) uniform Boolean database overcooking to zero**:
   On `uniformState (Fin 4)`, when 1 of 4 items is marked (`λ = 1/4`), 1 step of
   standard Grover achieves `successWeight = 1` while 2 steps drop back to `1/4`.
   When 3 of 4 items are marked (`λ = 3/4 ≥ λ₀ = 1/4`), even 1 step of standard
   Grover collapses `successWeight` from `3/4` to `0`, whereas compiled π/3
   reaches `63/64` and compiled 2014 search preserves `≥ 3/4`.
3. **Unified bit-flip query separation at small `λ₀ = 1/10000`, `δ = 1/2`**:
   In the identical `QueryConstruction.queries` model, 2014 fixed-point search
   uses at most `140` bit-flip queries to guarantee `failureWeight ≤ 1/4` across
   all `λ ≥ 1/10000`, whereas 8 levels of π/3 search consume `6560` bit-flip
   queries and still fail to reach `failureWeight ≤ 1/4` at `λ = 1/10000`.
-/

@[expose] public section

namespace QFixLean.Examples

open FixedPoint FixedPoint.QueryConstruction FixedPoint.QueryAlgorithm

noncomputable section

/-- Time-ordered phase schedule for `ℓ` standard Grover (`π, π`) reflections. -/
def standardGroverSchedule (ℓ : ℕ) : List (ℝ × ℝ) :=
  List.replicate ℓ (Real.pi, Real.pi)

/-- Full bit-flip oracle circuit for `ℓ` standard Grover steps, including initial `A`. -/
def standardGroverConstruction (ℓ : ℕ) : QueryConstruction :=
  QueryConstruction.complete (standardGroverSchedule ℓ)

theorem standardGroverConstruction_queries (ℓ : ℕ) :
    (standardGroverConstruction ℓ).queries = 2 * ℓ := by
  have hc := (QueryConstruction.complete_counts (standardGroverSchedule ℓ)).1
  simpa [standardGroverConstruction, standardGroverSchedule] using hc

section GeneralStandardGrover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Standard Grover output after `ℓ` `(π, π)` iterations on prepared state `ψ₀`. -/
def standardGrover (ψ₀ : PureState E) {P : E →L[ℂ] E} (hP : IsStarProjection P)
    (ℓ : ℕ) : PureState E :=
  FixedPoint.output ψ₀ hP (standardGroverSchedule ℓ)

/-- Compiled bit-oracle execution of `ℓ` standard Grover steps from clean `(s₀, 0)`. -/
def standardGroverRun (A : unitary (E →L[ℂ] E)) (s₀ : PureState E)
    {P : E →L[ℂ] E} (hP : IsStarProjection P) (ℓ : ℕ) : Ancilla.Space E :=
  (QueryConstruction.interpret A s₀ hP (standardGroverConstruction ℓ) :
    Ancilla.Space E →L[ℂ] Ancilla.Space E) (Ancilla.embed (s₀ : E))

theorem standardGroverRun_eq_embed (A : unitary (E →L[ℂ] E)) (s₀ : PureState E)
    {P : E →L[ℂ] E} (hP : IsStarProjection P) (ℓ : ℕ) :
    standardGroverRun A s₀ hP ℓ =
      Ancilla.embed (standardGrover (PureState.map A s₀) hP ℓ : E) :=
  QueryConstruction.interpret_complete_embed A s₀ hP _

theorem standardGroverRun_clean (A : unitary (E →L[ℂ] E)) (s₀ : PureState E)
    {P : E →L[ℂ] E} (hP : IsStarProjection P) (ℓ : ℕ) :
    (standardGroverRun A s₀ hP ℓ).snd = 0 := by
  rw [standardGroverRun_eq_embed, Ancilla.embed_snd]

end GeneralStandardGrover

/-! ## 1. Equal-query comparison on `rationalState` `(3/5, 4/5)` -/

/-- Exact vector after two standard Grover `(π, π)` steps on `(3/5, 4/5)`. -/
theorem rationalState_standardGrover_two_vector :
    (standardGrover rationalState firstBasisTarget_isStarProjection 2 : QubitSpace) =
      WithLp.toLp 2 ![(-237 / 3125 : ℂ), (-3116 / 3125 : ℂ)] := by
  change (FixedPoint.execute rationalState firstBasisTarget_isStarProjection
    [(Real.pi, Real.pi), (Real.pi, Real.pi)] : QubitSpace →L[ℂ] QubitSpace)
      (rationalState : QubitSpace) = _
  rw [FixedPoint.execute_pair]
  change (FixedPoint.iterate rationalState firstBasisTarget_isStarProjection
    Real.pi Real.pi : QubitSpace →L[ℂ] QubitSpace)
      ((FixedPoint.iterate rationalState firstBasisTarget_isStarProjection
        Real.pi Real.pi : QubitSpace →L[ℂ] QubitSpace) (rationalState : QubitSpace)) = _
  rw [rationalState_iterate_pi_direct]
  simp only [FixedPoint.coe_iterate, mul_apply_eq_comp, phaseRotation_pi]
  ext i
  fin_cases i <;>
    norm_num [sub_apply, firstBasisTarget_apply, PureState.projection_apply,
      rationalState, PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]

/-- Standard Grover success probabilities at 0, 1, and 2 steps on `(3/5, 4/5)`:
`9/25` → `13689/15625` → `56169/9765625 < 1/100`. -/
theorem rationalState_standardGrover_overrotation :
    successWeight firstBasisTarget
      (standardGrover rationalState firstBasisTarget_isStarProjection 0 : QubitSpace) =
        (9 / 25 : ℝ) ∧
    successWeight firstBasisTarget
      (standardGrover rationalState firstBasisTarget_isStarProjection 1 : QubitSpace) =
        (13689 / 15625 : ℝ) ∧
    successWeight firstBasisTarget
      (standardGrover rationalState firstBasisTarget_isStarProjection 2 : QubitSpace) =
        (56169 / 9765625 : ℝ) ∧
    successWeight firstBasisTarget
      (standardGrover rationalState firstBasisTarget_isStarProjection 2 : QubitSpace) <
        (1 / 100 : ℝ) := by
  have h0 : successWeight firstBasisTarget
      (standardGrover rationalState firstBasisTarget_isStarProjection 0 : QubitSpace) =
        (9 / 25 : ℝ) := rationalState_success
  have h1 : successWeight firstBasisTarget
      (standardGrover rationalState firstBasisTarget_isStarProjection 1 : QubitSpace) =
        (13689 / 15625 : ℝ) := by
    change successWeight firstBasisTarget
      ((FixedPoint.iterate rationalState firstBasisTarget_isStarProjection
        Real.pi Real.pi : QubitSpace →L[ℂ] QubitSpace) (rationalState : QubitSpace)) = _
    rw [rationalState_iterate_pi_weights.1]
    norm_num
  have h2 : successWeight firstBasisTarget
      (standardGrover rationalState firstBasisTarget_isStarProjection 2 : QubitSpace) =
        (56169 / 9765625 : ℝ) := by
    rw [rationalState_standardGrover_two_vector]
    norm_num [successWeight, firstBasisTarget_apply, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
  refine ⟨h0, h1, h2, ?_⟩
  rw [h2]
  norm_num

/-- Head-to-head comparison at `Q = 4` bit-flip queries on `rationalPreparation`
(`λ = 9/25 ≥ λ₀ = 1/4`, `δ = 1/2`): standard Grover drops below `1%`, whereas
2014 fixed-point search guarantees `≥ 75%`, both with clean restored ancillas. -/
theorem rational_four_query_comparison :
    let Cg := standardGroverConstruction 2
    let Cf := selectedConstruction (1 / 4) (1 / 2)
    let vg := standardGroverRun rationalPreparation basisZero
      firstBasisTarget_isStarProjection 2
    let vf := selectedRun rationalPreparation basisZero
      firstBasisTarget_isStarProjection (1 / 4) (1 / 2)
    Cg.queries = 4 ∧ Cf.queries = 4 ∧
    vg.snd = 0 ∧ vf.snd = 0 ∧
    successWeight (Ancilla.lift firstBasisTarget) vg < (1 / 100 : ℝ) ∧
    (3 / 4 : ℝ) ≤ successWeight (Ancilla.lift firstBasisTarget) vf := by
  dsimp only
  have hspec := rational_selected_spec
  dsimp only at hspec
  rcases hspec with ⟨_, _, _, hclean_f, _, hs_f, hq_f, _, _, _, _⟩
  refine ⟨standardGroverConstruction_queries 2, hq_f,
    standardGroverRun_clean _ _ _ _, hclean_f, ?_, hs_f⟩
  rw [standardGroverRun_eq_embed, rationalPreparation_basisZero,
    Ancilla.successWeight_embed]
  exact rationalState_standardGrover_overrotation.2.2.2

/-! ## 2. Four-item (`Fin 4`) Boolean database: certainty vs. collapse to zero -/

abbrev FourDatabase := FiniteSearch.Space (Fin 4)

/-- Uniform superposition `(1/2, 1/2, 1/2, 1/2)` over `Fin 4`. -/
def fourUniform : PureState FourDatabase := FiniteSearch.uniformState (Fin 4)

theorem fourUniform_apply (i : Fin 4) :
    (fourUniform : FourDatabase) i = (1 / 2 : ℂ) := by
  rw [fourUniform, FiniteSearch.uniformState_apply]
  have hsqrt : Real.sqrt (Fintype.card (Fin 4)) = 2 := by
    rw [Fintype.card_fin]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hsqrt]
  norm_num

/-- Boolean predicate marking exactly item `0` (`|M| = 1`, `λ = 1/4`). -/
def oneMarked4 : Fin 4 → Bool := fun i => i == 0

/-- Boolean predicate marking items `0, 1, 2` (`|M| = 3`, `λ = 3/4 ≥ λ₀ = 1/4`). -/
def threeMarked4 : Fin 4 → Bool := fun i => i != 3

theorem oneMarked4_initial_success :
    successWeight (FiniteSearch.markedProjection oneMarked4)
      (fourUniform : FourDatabase) = (1 / 4 : ℝ) := by
  rw [fourUniform, FiniteSearch.uniformState_successWeight]
  have hc : FiniteSearch.markedCount oneMarked4 = 1 := by decide
  rw [hc, Fintype.card_fin]
  norm_num

theorem threeMarked4_initial_success :
    successWeight (FiniteSearch.markedProjection threeMarked4)
      (fourUniform : FourDatabase) = (3 / 4 : ℝ) := by
  rw [fourUniform, FiniteSearch.uniformState_successWeight]
  have hc : FiniteSearch.markedCount threeMarked4 = 3 := by decide
  rw [hc, Fintype.card_fin]
  norm_num

/-- On 1-of-4 search, 1 step of standard Grover reaches `1`, while 2 steps
over-rotate back down to `1/4`. -/
theorem oneMarked4_standardGrover_oscillation :
    successWeight (FiniteSearch.markedProjection oneMarked4)
      (standardGrover fourUniform
        (FiniteSearch.isStarProjection_markedProjection oneMarked4) 1 : FourDatabase) = 1 ∧
    successWeight (FiniteSearch.markedProjection oneMarked4)
      (standardGrover fourUniform
        (FiniteSearch.isStarProjection_markedProjection oneMarked4) 2 : FourDatabase) =
        (1 / 4 : ℝ) := by
  have hvec1 : (standardGrover fourUniform
      (FiniteSearch.isStarProjection_markedProjection oneMarked4) 1 : FourDatabase) =
      WithLp.toLp 2 ![(-1 : ℂ), 0, 0, 0] := by
    change (FixedPoint.iterate fourUniform
      (FiniteSearch.isStarProjection_markedProjection oneMarked4) Real.pi Real.pi :
        FourDatabase →L[ℂ] FourDatabase) (fourUniform : FourDatabase) = _
    simp only [FixedPoint.coe_iterate, mul_apply_eq_comp, phaseRotation_pi]
    ext i
    fin_cases i <;>
      norm_num [sub_apply, FiniteSearch.markedProjection_apply, oneMarked4,
        PureState.projection_apply, fourUniform_apply, PiLp.inner_apply,
        Fin.sum_univ_four, map_ofNat]
  have hvec2 : (standardGrover fourUniform
      (FiniteSearch.isStarProjection_markedProjection oneMarked4) 2 : FourDatabase) =
      WithLp.toLp 2 ![(1 / 2 : ℂ), (-1 / 2 : ℂ), (-1 / 2 : ℂ), (-1 / 2 : ℂ)] := by
    change (FixedPoint.execute fourUniform
      (FiniteSearch.isStarProjection_markedProjection oneMarked4)
      [(Real.pi, Real.pi), (Real.pi, Real.pi)] : FourDatabase →L[ℂ] FourDatabase)
        (fourUniform : FourDatabase) = _
    rw [FixedPoint.execute_pair]
    change (FixedPoint.iterate fourUniform
      (FiniteSearch.isStarProjection_markedProjection oneMarked4) Real.pi Real.pi :
        FourDatabase →L[ℂ] FourDatabase)
      ((standardGrover fourUniform
        (FiniteSearch.isStarProjection_markedProjection oneMarked4) 1 : FourDatabase)) = _
    rw [hvec1]
    simp only [FixedPoint.coe_iterate, mul_apply_eq_comp, phaseRotation_pi]
    ext i
    fin_cases i <;>
      norm_num [sub_apply, FiniteSearch.markedProjection_apply, oneMarked4,
        PureState.projection_apply, fourUniform_apply, PiLp.inner_apply,
        Fin.sum_univ_four, map_ofNat]
  constructor
  · rw [hvec1]
    norm_num [successWeight, FiniteSearch.markedProjection_apply, oneMarked4,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  · rw [hvec2]
    norm_num [successWeight, FiniteSearch.markedProjection_apply, oneMarked4,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]

/-- When 3 of 4 items are marked (`λ = 3/4 ≥ λ₀ = 1/4`), a single step of
standard Grover collapses success probability to `0`, whereas compiled π/3
raises it to `63/64` and compiled 2014 fixed-point search keeps it `≥ 3/4`. -/
theorem threeMarked4_collapse_vs_fixedPoint :
    let hP := FiniteSearch.isStarProjection_markedProjection threeMarked4
    let U₁ : unitary (FourDatabase →L[ℂ] FourDatabase) := 1
    let v_grover := standardGroverRun U₁ fourUniform hP 1
    let v_pi3 := PiOverThree.queryRun U₁ fourUniform hP 1
    let v_ylc := selectedRun U₁ fourUniform hP (1 / 4) (1 / 2)
    successWeight (Ancilla.lift (FiniteSearch.markedProjection threeMarked4)) v_grover = 0 ∧
    successWeight (Ancilla.lift (FiniteSearch.markedProjection threeMarked4)) v_pi3 =
      (63 / 64 : ℝ) ∧
    (3 / 4 : ℝ) ≤
      successWeight (Ancilla.lift (FiniteSearch.markedProjection threeMarked4)) v_ylc ∧
    v_grover.snd = 0 ∧ v_pi3.snd = 0 ∧ v_ylc.snd = 0 := by
  dsimp only
  set P := FiniteSearch.markedProjection threeMarked4
  set hP := FiniteSearch.isStarProjection_markedProjection threeMarked4
  set U₁ : unitary (FourDatabase →L[ℂ] FourDatabase) := 1
  have hvec_g : (standardGrover fourUniform hP 1 : FourDatabase) =
      WithLp.toLp 2 ![(0 : ℂ), 0, 0, 1] := by
    change (FixedPoint.iterate fourUniform hP Real.pi Real.pi :
      FourDatabase →L[ℂ] FourDatabase) (fourUniform : FourDatabase) = _
    simp only [FixedPoint.coe_iterate, mul_apply_eq_comp, phaseRotation_pi]
    ext i
    fin_cases i <;>
      norm_num [P, sub_apply, FiniteSearch.markedProjection_apply, threeMarked4,
        PureState.projection_apply, fourUniform_apply, PiLp.inner_apply,
        Fin.sum_univ_four, map_ofNat]
  have hg : successWeight (Ancilla.lift P) (standardGroverRun U₁ fourUniform hP 1) = 0 := by
    rw [standardGroverRun_eq_embed, PureState.map_one, Ancilla.successWeight_embed, hvec_g]
    norm_num [P, successWeight, FiniteSearch.markedProjection_apply, threeMarked4,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  have hpi3_spec := PiOverThree.querySearchConstruction_spec U₁ fourUniform hP 1
  dsimp only at hpi3_spec
  have hε : failureWeight P ((U₁ : FourDatabase →L[ℂ] FourDatabase) (fourUniform : FourDatabase)) =
      (1 / 4 : ℝ) := by
    change failureWeight P (fourUniform : FourDatabase) = _
    have hs := fourUniform.successWeight_add_failureWeight hP
    rw [threeMarked4_initial_success] at hs
    linarith
  have hpi3 : successWeight (Ancilla.lift P) (PiOverThree.queryRun U₁ fourUniform hP 1) =
      (63 / 64 : ℝ) := by
    rw [hpi3_spec.2.2.2.2.2.1, hε]
    norm_num
  have hinput : (1 / 4 : ℝ) ≤
      successWeight P (PureState.map U₁ fourUniform : FourDatabase) := by
    rw [PureState.map_one, threeMarked4_initial_success]
    norm_num
  have hylc_spec := selected_spec U₁ fourUniform hP
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hinput
  dsimp only at hylc_spec
  have hylc : (3 / 4 : ℝ) ≤
      successWeight (Ancilla.lift P) (selectedRun U₁ fourUniform hP (1 / 4) (1 / 2)) := by
    have hb := hylc_spec.2.2.2.2.2.1
    linarith
  exact ⟨hg, hpi3, hylc, standardGroverRun_clean U₁ fourUniform hP 1,
    hpi3_spec.2.2.1, hylc_spec.2.2.2.1⟩

/-! ## 3. Quantitative query separation in the unified bit-flip oracle model -/

/-- At promise `λ₀ = 1/10000` and tolerance `δ = 1/2` (target failure `≤ 1/4`),
2014 fixed-point search uses at most `140` bit-flip queries, whereas level-8
π/3 search uses `6560` bit-flip queries (`> 46×` more). -/
theorem bitOracle_query_budget_separation :
    (selectedConstruction (1 / 10000) (1 / 2)).queries ≤ 140 ∧
    (PiOverThree.querySearchConstruction 8).queries = 6560 := by
  constructor
  · have hlt := Parameters.queries_lt_bound_add_two
      (by norm_num : (0 : ℝ) < 1 / 10000)
      (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    rw [← selected_queries] at hlt
    have hsqrt : Real.sqrt (1 / 10000 : ℝ) = (1 / 100 : ℝ) :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    have hlog4 : Real.log ((2 : ℝ) / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
      rw [show ((2 : ℝ) / (1 / 2 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hbound : Parameters.bound (1 / 10000) (1 / 2) < (139 : ℝ) := by
      unfold Parameters.bound
      rw [hlog4, hsqrt]
      have hlog2 := Real.log_two_lt_d9
      linarith
    have hq_real : ((selectedConstruction (1 / 10000) (1 / 2)).queries : ℝ) < 141 := by
      linarith
    have hq_nat : (selectedConstruction (1 / 10000) (1 / 2)).queries < 141 := by
      exact_mod_cast hq_real
    omega
  · rw [PiOverThree.querySearchConstruction_queries]
    norm_num

/-- Quantitative separation in the unified bit-flip oracle model:
for any Hilbert space `E`, unitary `A`, reference `s₀`, and orthogonal `P`
whose prepared state has exact success probability `1 / 10000`:
- `selectedRun` (`≤ 140` bit-flip queries) achieves `failureWeight ≤ 1 / 4`;
- `PiOverThree.queryRun` at `k = 8` (`6560` bit-flip queries) still has
  `failureWeight > 1 / 4`. -/
theorem unified_bitOracle_scaling_separation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : unitary (E →L[ℂ] E)) (s₀ : PureState E)
    {P : E →L[ℂ] E} (hP : IsStarProjection P)
    (hinit : successWeight P ((A : E →L[ℂ] E) (s₀ : E)) = (1 / 10000 : ℝ)) :
    (selectedConstruction (1 / 10000) (1 / 2)).queries ≤ 140 ∧
    failureWeight (Ancilla.lift P) (selectedRun A s₀ hP (1 / 10000) (1 / 2)) ≤ (1 / 4 : ℝ) ∧
    (PiOverThree.querySearchConstruction 8).queries = 6560 ∧
    (1 / 4 : ℝ) < failureWeight (Ancilla.lift P) (PiOverThree.queryRun A s₀ hP 8) := by
  have hsep := bitOracle_query_budget_separation
  have hinput : (1 / 10000 : ℝ) ≤ successWeight P (PureState.map A s₀ : E) := by
    change (1 / 10000 : ℝ) ≤ successWeight P ((A : E →L[ℂ] E) (s₀ : E))
    linarith
  have hylc := selected_spec A s₀ hP
    (by norm_num : (1 / 10000 : ℝ) ∈ Set.Ioc (0 : ℝ) 1)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hinput
  dsimp only at hylc
  have hf_ylc : failureWeight (Ancilla.lift P)
      (selectedRun A s₀ hP (1 / 10000) (1 / 2)) ≤ (1 / 4 : ℝ) := by
    have hb := hylc.2.2.2.2.1
    linarith
  have hpi3 := PiOverThree.querySearchConstruction_spec A s₀ hP 8
  dsimp only at hpi3
  have hε : failureWeight P ((A : E →L[ℂ] E) (s₀ : E)) = (9999 / 10000 : ℝ) := by
    have hsum := (PureState.map A s₀).successWeight_add_failureWeight hP
    change successWeight P ((A : E →L[ℂ] E) (s₀ : E)) +
      failureWeight P ((A : E →L[ℂ] E) (s₀ : E)) = 1 at hsum
    linarith
  have hf_pi3 : (1 / 4 : ℝ) <
      failureWeight (Ancilla.lift P) (PiOverThree.queryRun A s₀ hP 8) := by
    rw [hpi3.2.2.2.1, hε]
    have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -(1 / 10000 : ℝ)) ((3 : ℕ) ^ 8)
    have hrew : (1 : ℝ) + -(1 / 10000 : ℝ) = (9999 / 10000 : ℝ) := by norm_num
    have hnum : (1 : ℝ) + (((3 : ℕ) ^ 8 : ℕ) : ℝ) * -(1 / 10000 : ℝ) =
        (3439 / 10000 : ℝ) := by norm_num
    rw [hrew, hnum] at hbern
    exact lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 3439 / 10000) hbern
  exact ⟨hsep.1, hf_ylc, hsep.2, hf_pi3⟩

end
end QFixLean.Examples
