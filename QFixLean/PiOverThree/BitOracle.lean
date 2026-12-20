module

public import QFixLean.PiOverThree.Resources
public import QFixLean.FixedPoint.Compilation
import Lean.Elab.Tactic.Omega

/-!
# Bit-flip oracle compilation of recursive π/3 search

`PiOverThree.Resources` counts selective target-phase calls `(3^k - 1) / 2`,
whereas `FixedPoint.Resources` compiles target phases into target-controlled
bit-flip oracle calls on `Ancilla.Space E` using `FixedPoint.QueryConstruction`.

This module compiles `PiOverThree.Construction` into the exact same
`FixedPoint.QueryConstruction` syntax and `QueryConstruction.interpret`
semantics. Every forward or inverse `±π/3` target phase uses two bit-flip
queries and one ancilla phase, restoring the clean ancilla to zero at every
node so the single ancilla bit is reused throughout the `k`-level recursion.
Thus both fixed-point algorithms share one common bit-flip oracle model:
level `k` of π/3 search uses `3^k - 1` bit-flip queries, `(3^k + 1) / 2`
forward `U` calls, and `(3^k - 1) / 2` inverse `U†` calls.
-/

@[expose] public section

namespace QFixLean.PiOverThree

noncomputable section

namespace Construction

/-- Compile one signed π/3 primitive into the shared bit-flip oracle language. -/
def compileGate : Primitive → Bool → FixedPoint.QueryConstruction
  | .base, false => .gate .prepare
  | .base, true => .gate .unprepare
  | .source, false => .gate (.referencePhase (Real.pi / 3))
  | .source, true => .gate (.referencePhase (-(Real.pi / 3)))
  | .target, false => FixedPoint.QueryConstruction.targetPhase (Real.pi / 3)
  | .target, true => FixedPoint.QueryConstruction.targetPhase (-(Real.pi / 3))

/-- Compile an entire π/3 construction tree into `FixedPoint.QueryConstruction`. -/
def compileBitOracle : Construction → FixedPoint.QueryConstruction
  | .gate kind inverse => compileGate kind inverse
  | .mul left right => compileBitOracle left * compileBitOracle right

@[simp]
theorem compileBitOracle_gate (kind : Primitive) (inverse : Bool) :
    compileBitOracle (.gate kind inverse) = compileGate kind inverse := rfl

@[simp]
theorem compileBitOracle_mul (left right : Construction) :
    compileBitOracle (left * right) = compileBitOracle left * compileBitOracle right := rfl

/-- Each forward or inverse target phase compiles to two bit-flip oracle calls. -/
theorem compileBitOracle_queries (C : Construction) :
    C.compileBitOracle.queries = 2 * C.targetQueries := by
  induction C with
  | gate kind inverse =>
    cases kind <;> cases inverse <;> rfl
  | mul left right ihl ihr =>
    change (left.compileBitOracle * right.compileBitOracle).queries =
      2 * ((left * right).targetQueries)
    dsimp only [FixedPoint.QueryConstruction.queries, targetQueries] at *
    rw [FixedPoint.QueryConstruction.count_mul, count_mul, ihl, ihr, Nat.mul_add]

/-- Forward and inverse base calls sum to the total base calls of `C`. -/
theorem compileBitOracle_baseCalls_total (C : Construction) :
    C.compileBitOracle.prepareCalls + C.compileBitOracle.unprepareCalls = C.baseCalls := by
  induction C with
  | gate kind inverse =>
    cases kind <;> cases inverse <;> rfl
  | mul left right ihl ihr =>
    change (left.compileBitOracle * right.compileBitOracle).prepareCalls +
      (left.compileBitOracle * right.compileBitOracle).unprepareCalls =
      (left * right).baseCalls
    dsimp only [FixedPoint.QueryConstruction.prepareCalls,
      FixedPoint.QueryConstruction.unprepareCalls, baseCalls] at *
    rw [FixedPoint.QueryConstruction.count_mul, FixedPoint.QueryConstruction.count_mul,
      count_mul]
    omega

/-- Taking the structural adjoint swaps `prepare` (`U`) and `unprepare` (`U†`) counts. -/
theorem compileBitOracle_adjoint_prepare_unprepare (C : Construction) :
    C.adjoint.compileBitOracle.prepareCalls = C.compileBitOracle.unprepareCalls ∧
    C.adjoint.compileBitOracle.unprepareCalls = C.compileBitOracle.prepareCalls := by
  induction C with
  | gate kind inverse =>
    cases kind <;> cases inverse <;> exact ⟨rfl, rfl⟩
  | mul left right ihl ihr =>
    change (right.adjoint.compileBitOracle * left.adjoint.compileBitOracle).prepareCalls =
        (left.compileBitOracle * right.compileBitOracle).unprepareCalls ∧
      (right.adjoint.compileBitOracle * left.adjoint.compileBitOracle).unprepareCalls =
        (left.compileBitOracle * right.compileBitOracle).prepareCalls
    dsimp only [FixedPoint.QueryConstruction.prepareCalls,
      FixedPoint.QueryConstruction.unprepareCalls] at *
    simp only [FixedPoint.QueryConstruction.count_mul, ihl.1, ihl.2, ihr.1, ihr.2]
    omega

theorem compileBitOracle_referencePhases (C : Construction) :
    C.compileBitOracle.referencePhases = C.sourceCalls := by
  induction C with
  | gate kind inverse =>
    cases kind <;> cases inverse <;> rfl
  | mul left right ihl ihr =>
    change (left.compileBitOracle * right.compileBitOracle).referencePhases =
      (left * right).sourceCalls
    dsimp only [FixedPoint.QueryConstruction.referencePhases, sourceCalls] at *
    rw [FixedPoint.QueryConstruction.count_mul, count_mul, ihl, ihr]

theorem compileBitOracle_ancillaPhases (C : Construction) :
    C.compileBitOracle.ancillaPhases = C.targetQueries := by
  induction C with
  | gate kind inverse =>
    cases kind <;> cases inverse <;> rfl
  | mul left right ihl ihr =>
    change (left.compileBitOracle * right.compileBitOracle).ancillaPhases =
      (left * right).targetQueries
    dsimp only [FixedPoint.QueryConstruction.ancillaPhases, targetQueries] at *
    rw [FixedPoint.QueryConstruction.count_mul, count_mul, ihl, ihr]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Exact clean-ancilla semantics: the compiled bit-oracle circuit acts on
`Ancilla.embed v` identically to `C.interpret`, restoring the ancilla to zero
at every step without input normalization or nondegeneracy assumptions. -/
theorem interpret_compileBitOracle_embed (U : unitary (E →L[ℂ] E)) (s : PureState E)
    {P : E →L[ℂ] E} (hP : IsStarProjection P) (C : Construction) (v : E) :
    (FixedPoint.QueryConstruction.interpret U s hP C.compileBitOracle :
      Ancilla.Space E →L[ℂ] Ancilla.Space E) (Ancilla.embed v) =
      Ancilla.embed ((C.interpret U s hP : E →L[ℂ] E) v) := by
  induction C generalizing v with
  | gate kind inverse =>
    cases kind with
    | base =>
      cases inverse with
      | false => exact Ancilla.liftUnitary_embed U v
      | true => exact Ancilla.liftUnitary_embed (star U) v
    | source =>
      cases inverse with
      | false =>
        exact Ancilla.liftUnitary_embed
          (phaseRotationUnitary s.isStarProjection_projection (Real.pi / 3)) v
      | true =>
        rw [show compileBitOracle (.gate .source true) =
          .gate (.referencePhase (-(Real.pi / 3))) from rfl]
        change (Ancilla.liftUnitary
          (phaseRotationUnitary s.isStarProjection_projection (-(Real.pi / 3))) :
            Ancilla.Space E →L[ℂ] Ancilla.Space E) (Ancilla.embed v) =
          Ancilla.embed ((star (phaseRotation s.projection (Real.pi / 3))) v)
        rw [Ancilla.liftUnitary_embed, coe_phaseRotationUnitary,
          star_phaseRotation s.isStarProjection_projection.isSelfAdjoint]
    | target =>
      cases inverse with
      | false =>
        exact FixedPoint.QueryConstruction.interpret_targetPhase_embed U s hP (Real.pi / 3) v
      | true =>
        rw [show compileBitOracle (.gate .target true) =
          FixedPoint.QueryConstruction.targetPhase (-(Real.pi / 3)) from rfl,
          FixedPoint.QueryConstruction.interpret_targetPhase_embed]
        change Ancilla.embed (phaseRotation P (-(Real.pi / 3)) v) =
          Ancilla.embed ((star (phaseRotation P (Real.pi / 3))) v)
        rw [star_phaseRotation hP.isSelfAdjoint]
  | mul left right ihl ihr =>
    change (FixedPoint.QueryConstruction.interpret U s hP left.compileBitOracle :
      Ancilla.Space E →L[ℂ] Ancilla.Space E)
      ((FixedPoint.QueryConstruction.interpret U s hP right.compileBitOracle :
        Ancilla.Space E →L[ℂ] Ancilla.Space E) (Ancilla.embed v)) = _
    rw [ihr, ihl]
    rfl

end Construction

/-- The `k`-level π/3 recursive search compiled to the shared bit-flip oracle syntax. -/
def querySearchConstruction (k : ℕ) : FixedPoint.QueryConstruction :=
  (searchConstruction k).compileBitOracle

/-- Direct syntax-traversal check at levels 0, 1, and 2: `0`, `2`, and `8` bit-flip queries. -/
theorem querySearchConstruction_small_queries :
    (querySearchConstruction 0).queries = 0 ∧
    (querySearchConstruction 1).queries = 2 ∧
    (querySearchConstruction 2).queries = 8 :=
  ⟨rfl, rfl, rfl⟩

/-- Subtraction-free bit-flip query identity `Q_k + 1 = 3^k`. -/
theorem querySearchConstruction_queries_add_one (k : ℕ) :
    (querySearchConstruction k).queries + 1 = (3 : ℕ) ^ k := by
  rw [querySearchConstruction, Construction.compileBitOracle_queries,
    searchConstruction_targetQueries_identity]

theorem querySearchConstruction_queries (k : ℕ) :
    (querySearchConstruction k).queries = (3 : ℕ) ^ k - 1 := by
  have h := querySearchConstruction_queries_add_one k
  omega

theorem querySearchConstruction_prepare_diff (k : ℕ) :
    (querySearchConstruction k).prepareCalls =
      (querySearchConstruction k).unprepareCalls + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hadj := Construction.compileBitOracle_adjoint_prepare_unprepare (searchConstruction k)
    dsimp only [querySearchConstruction, FixedPoint.QueryConstruction.prepareCalls,
      FixedPoint.QueryConstruction.unprepareCalls] at ih hadj ⊢
    simp only [searchConstruction_succ, Construction.compileBitOracle_mul,
      FixedPoint.QueryConstruction.count_mul, hadj.1, hadj.2]
    have hsrc : (Construction.source.compileBitOracle).count .prepare = 0 ∧
        (Construction.source.compileBitOracle).count .unprepare = 0 := ⟨rfl, rfl⟩
    have htar : (Construction.target.compileBitOracle).count .prepare = 0 ∧
        (Construction.target.compileBitOracle).count .unprepare = 0 := ⟨rfl, rfl⟩
    rw [hsrc.1, hsrc.2, htar.1, htar.2]
    omega

theorem querySearchConstruction_preparation_total (k : ℕ) :
    (querySearchConstruction k).prepareCalls +
      (querySearchConstruction k).unprepareCalls = (3 : ℕ) ^ k := by
  rw [querySearchConstruction, Construction.compileBitOracle_baseCalls_total,
    searchConstruction_baseCalls]

theorem querySearchConstruction_prepareCalls (k : ℕ) :
    (querySearchConstruction k).prepareCalls = ((3 : ℕ) ^ k + 1) / 2 := by
  have hd := querySearchConstruction_prepare_diff k
  have ht := querySearchConstruction_preparation_total k
  omega

theorem querySearchConstruction_unprepareCalls (k : ℕ) :
    (querySearchConstruction k).unprepareCalls = ((3 : ℕ) ^ k - 1) / 2 := by
  have hd := querySearchConstruction_prepare_diff k
  have ht := querySearchConstruction_preparation_total k
  omega

theorem querySearchConstruction_referencePhases (k : ℕ) :
    (querySearchConstruction k).referencePhases = ((3 : ℕ) ^ k - 1) / 2 := by
  rw [querySearchConstruction, Construction.compileBitOracle_referencePhases,
    searchConstruction_sourceCalls, searchConstruction_targetQueries]

theorem querySearchConstruction_ancillaPhases (k : ℕ) :
    (querySearchConstruction k).ancillaPhases = ((3 : ℕ) ^ k - 1) / 2 := by
  rw [querySearchConstruction, Construction.compileBitOracle_ancillaPhases,
    searchConstruction_targetQueries]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Execute the compiled `k`-level π/3 bit-oracle circuit on clean `(s, 0)`. -/
def queryRun (U : unitary (E →L[ℂ] E)) (s : PureState E)
    {P : E →L[ℂ] E} (hP : IsStarProjection P) (k : ℕ) : Ancilla.Space E :=
  (FixedPoint.QueryConstruction.interpret U s hP (querySearchConstruction k) :
    Ancilla.Space E →L[ℂ] Ancilla.Space E) (Ancilla.embed (s : E))

theorem queryRun_eq_embed (U : unitary (E →L[ℂ] E)) (s : PureState E)
    {P : E →L[ℂ] E} (hP : IsStarProjection P) (k : ℕ) :
    queryRun U s hP k =
      Ancilla.embed ((searchRecursion U s hP k : E →L[ℂ] E) (s : E)) := by
  unfold queryRun querySearchConstruction
  rw [Construction.interpret_compileBitOracle_embed, interpret_searchConstruction]

/-- Unified bit-oracle specification for π/3 search, directly comparable to
`FixedPoint.QueryAlgorithm.selected_spec` in the very same `QueryConstruction`
and `Ancilla.Space` resource model. -/
theorem querySearchConstruction_spec (U : unitary (E →L[ℂ] E)) (s : PureState E)
    {P : E →L[ℂ] E} (hP : IsStarProjection P) (k : ℕ) :
    let C := querySearchConstruction k
    let v := queryRun U s hP k
    let ε := failureWeight P ((U : E →L[ℂ] E) (s : E))
    v = Ancilla.embed ((searchRecursion U s hP k : E →L[ℂ] E) (s : E)) ∧
    ‖v‖ = 1 ∧ v.snd = 0 ∧
    failureWeight (Ancilla.lift P) v = ε ^ ((3 : ℕ) ^ k) ∧
    failureWeight (Ancilla.lift P) v = ε ^ (C.queries + 1) ∧
    successWeight (Ancilla.lift P) v = 1 - ε ^ ((3 : ℕ) ^ k) ∧
    C.queries = (3 : ℕ) ^ k - 1 ∧
    C.prepareCalls = ((3 : ℕ) ^ k + 1) / 2 ∧
    C.unprepareCalls = ((3 : ℕ) ^ k - 1) / 2 ∧
    C.prepareCalls + C.unprepareCalls = (3 : ℕ) ^ k ∧
    C.referencePhases = ((3 : ℕ) ^ k - 1) / 2 ∧
    C.ancillaPhases = ((3 : ℕ) ^ k - 1) / 2 := by
  dsimp only
  have hv := queryRun_eq_embed U s hP k
  have hnorm : ‖queryRun U s hP k‖ = 1 := by
    rw [hv, Ancilla.norm_embed]
    exact searchRecursion_normalized U s hP k
  have hclean : (queryRun U s hP k).snd = 0 := by
    rw [hv, Ancilla.embed_snd]
  have hf : failureWeight (Ancilla.lift P) (queryRun U s hP k) =
      failureWeight P ((U : E →L[ℂ] E) (s : E)) ^ ((3 : ℕ) ^ k) := by
    rw [hv, Ancilla.failureWeight_embed, searchRecursion_failureWeight]
  have hfq : failureWeight (Ancilla.lift P) (queryRun U s hP k) =
      failureWeight P ((U : E →L[ℂ] E) (s : E)) ^
        ((querySearchConstruction k).queries + 1) := by
    rw [hf, querySearchConstruction_queries_add_one]
  have hs : successWeight (Ancilla.lift P) (queryRun U s hP k) =
      1 - failureWeight P ((U : E →L[ℂ] E) (s : E)) ^ ((3 : ℕ) ^ k) := by
    rw [hv, Ancilla.successWeight_embed, searchRecursion_successWeight]
  exact ⟨hv, hnorm, hclean, hf, hfq, hs, querySearchConstruction_queries k,
    querySearchConstruction_prepareCalls k, querySearchConstruction_unprepareCalls k,
    querySearchConstruction_preparation_total k,
    querySearchConstruction_referencePhases k, querySearchConstruction_ancillaPhases k⟩

end
end QFixLean.PiOverThree
