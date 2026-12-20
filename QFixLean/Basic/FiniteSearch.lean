module

public import QFixLean.FixedPoint.Oracle
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite Boolean database search on `EuclideanSpace ℂ ι`

The main QFixLean theorems operate on an abstract complete complex inner-product
space `E` and an arbitrary orthogonal projection `IsStarProjection P`.
This module instantiates that abstract interface on any finite index set `ι`
(such as `Fin (2 ^ n)` for an `n`-qubit register) equipped with a classical
Boolean predicate `f : ι → Bool`:

1. `Space ι := EuclideanSpace ℂ ι` with computational basis states `basisState x`
   and the uniform superposition `uniformState ι` (for `[Nonempty ι]`).
2. `markedProjection f`, the orthogonal projection onto the subspace spanned by
   marked basis states `{x : ι | f x = true}`, supporting any number of solutions
   `0 ≤ |M| ≤ |ι|`.
3. Exact Born-rule initial probabilities `|M| / |ι|` and `1 - |M| / |ι|` on
   `uniformState ι`.
4. Exact classical reversible XOR action `|x⟩|b⟩ ↦ |x⟩|b ⊕ f(x)⟩` of
   `FixedPoint.Oracle.bitFlip (isStarProjection_markedProjection f)` on every
   computational basis state of the data-ancilla space.
-/

@[expose] public section

namespace QFixLean.FiniteSearch

noncomputable section

/-- The finite-dimensional Hilbert space indexed by `ι` with the physical `ℓ²` norm. -/
abbrev Space (ι : Type*) := EuclideanSpace ℂ ι

section BasisAndProjector

variable {ι : Type*} [Fintype ι]

/-- Number of marked items satisfying the Boolean predicate `f`. -/
def markedCount (f : ι → Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = true).card

/-- Number of unmarked items. -/
def unmarkedCount (f : ι → Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = false).card

theorem markedCount_add_unmarkedCount (f : ι → Bool) :
    markedCount f + unmarkedCount f = Fintype.card ι := by
  classical
  unfold markedCount unmarkedCount Fintype.card
  have hdisj : Disjoint
      (Finset.univ.filter fun x : ι => f x = true)
      (Finset.univ.filter fun x : ι => f x = false) := by
    rw [Finset.disjoint_filter]
    intro x _ ht hf
    rw [ht] at hf
    exact Bool.noConfusion hf
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  cases f x <;> simp

/-- Computational basis state `|x⟩` in `EuclideanSpace ℂ ι`. -/
def basisState [DecidableEq ι] (x : ι) : PureState (Space ι) :=
  ⟨WithLp.toLp 2 (fun y : ι => if y = x then (1 : ℂ) else 0), by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ y : ι, ‖(if y = x then (1 : ℂ) else 0)‖ ^ 2) = 1 := by
      simp [apply_ite norm]
    rw [hsum, Real.sqrt_one]⟩

@[simp]
theorem basisState_apply [DecidableEq ι] (x y : ι) :
    (basisState x : Space ι) y = if y = x then 1 else 0 := rfl

/-- Raw linear map retaining coordinates where `f x = true`. -/
def markedLinearMap (f : ι → Bool) : Space ι →ₗ[ℂ] Space ι where
  toFun v := WithLp.toLp 2 (fun x : ι => if f x then v x else 0)
  map_add' u v := by
    ext x
    cases h : f x <;> simp [h]
  map_smul' c v := by
    ext x
    cases h : f x <;> simp [h]

/-- Continuous orthogonal projection onto the marked computational subspace. -/
def markedProjection (f : ι → Bool) : Space ι →L[ℂ] Space ι :=
  (markedLinearMap f).mkContinuous 1 fun v => by
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro x _
    cases h : f x <;> simp [markedLinearMap, h]

@[simp]
theorem markedProjection_apply (f : ι → Bool) (v : Space ι) (x : ι) :
    markedProjection f v x = if f x then v x else 0 := rfl

@[simp]
theorem markedProjection_false :
    markedProjection (fun _ : ι => false) = (0 : Space ι →L[ℂ] Space ι) := by
  ext v x
  simp

@[simp]
theorem markedProjection_true :
    markedProjection (fun _ : ι => true) = (1 : Space ι →L[ℂ] Space ι) := by
  ext v x
  simp

/-- `markedProjection f` is an orthogonal (`*`-idempotent) projection for any `f`,
regardless of the number of marked items (`0`, `1`, or arbitrary `M`). -/
theorem isStarProjection_markedProjection (f : ι → Bool) :
    IsStarProjection (markedProjection f) := by
  refine ⟨?_, ?_⟩
  · ext v x
    change markedProjection f (markedProjection f v) x = markedProjection f v x
    cases h : f x <;> simp [h]
  · change star (markedProjection f) = markedProjection f
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro u w
    simp only [PiLp.inner_apply, markedProjection_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases f x <;> simp

/-- Data-ancilla computational basis state `|x⟩|b⟩` in `Ancilla.Space (Space ι)`. -/
def oracleBasis [DecidableEq ι] (x : ι) (b : Bool) : Ancilla.Space (Space ι) :=
  if b then Ancilla.mk 0 (basisState x : Space ι)
  else Ancilla.mk (basisState x : Space ι) 0

/-- The abstract projector bit-flip unitary `Oracle.bitFlip` acts on every
computational basis state `|x⟩|b⟩` as the textbook reversible Boolean oracle
`|x⟩|b ⊕ f(x)⟩`. -/
theorem bitFlip_oracleBasis [DecidableEq ι] (f : ι → Bool) (x : ι) (b : Bool) :
    (FixedPoint.Oracle.bitFlip (isStarProjection_markedProjection f) :
      Ancilla.Space (Space ι) →L[ℂ] Ancilla.Space (Space ι)) (oracleBasis x b) =
      oracleBasis x (Bool.xor b (f x)) := by
  cases b <;> cases hfx : f x
  all_goals
    apply Ancilla.ext <;> ext y <;>
      by_cases hy : y = x <;>
      simp [oracleBasis, FixedPoint.Oracle.bitFlipOp_fst, FixedPoint.Oracle.bitFlipOp_snd,
        sub_apply, hy, hfx]

end BasisAndProjector

section UniformSuperposition

variable (ι : Type*) [Fintype ι] [Nonempty ι]

/-- Equal-amplitude uniform superposition `(1 / √|ι|) ∑_x |x⟩`. -/
def uniformState : PureState (Space ι) :=
  ⟨WithLp.toLp 2 (fun _ : ι => ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ)), by
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [EuclideanSpace.norm_eq]
    have hterm : ‖((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ)‖ ^ 2 =
        1 / (Fintype.card ι : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
        Real.sq_sqrt hpos.le]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hterm]
    rw [mul_one_div_cancel hpos.ne', Real.sqrt_one]⟩

@[simp]
theorem uniformState_apply (x : ι) :
    (uniformState ι : Space ι) x = ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) := rfl

variable {ι}

/-- Initial Born success probability of the uniform superposition equals `|M| / |ι|`. -/
theorem uniformState_successWeight (f : ι → Bool) :
    successWeight (markedProjection f) (uniformState ι : Space ι) =
      (markedCount f : ℝ) / (Fintype.card ι : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [successWeight, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : ι,
      ‖markedProjection f (uniformState ι : Space ι) x‖ ^ 2 =
        if f x = true then 1 / (Fintype.card ι : ℝ) else 0 := by
    intro x
    cases hfx : f x
    · simp [hfx]
    · simp only [markedProjection_apply, hfx, ↓reduceIte, uniformState_apply,
        Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt hpos.le]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rfl

/-- Initial Born failure probability of the uniform superposition equals `1 - |M| / |ι|`. -/
theorem uniformState_failureWeight (f : ι → Bool) :
    failureWeight (markedProjection f) (uniformState ι : Space ι) =
      1 - (markedCount f : ℝ) / (Fintype.card ι : ℝ) := by
  have hsum := (uniformState ι).successWeight_add_failureWeight
    (isStarProjection_markedProjection f)
  rw [uniformState_successWeight] at hsum
  linarith

end UniformSuperposition

end
end QFixLean.FiniteSearch
