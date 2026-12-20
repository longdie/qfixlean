module

public import QFixLean.Basic.Probability
public import QFixLean.Basic.Unitary

/-!
# Global-phase equivalence and rank-one density projections

`PureState E` retains exact vectors so that linear superpositions, ancilla
uncomputation, and relative phases remain directly available during algorithm
proofs. Physically, two normalized vectors represent the same quantum pure state
when they differ by a unit-modulus global phase `z ∈ ℂ` (`‖z‖ = 1`).

This module formalizes that ray equivalence relation (`PureState.PhaseEquiv`),
its quotient (`ProjectiveState E`), invariance of projective measurement weights,
unitary equivariance, and the density-operator characterization:
two normalized pure states are phase-equivalent if and only if their rank-one
orthogonal projections `|ψ⟩⟨ψ|` (`PureState.projection`) are equal.
-/

@[expose] public section

namespace QFixLean

noncomputable section

namespace PureState

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Physical pure-state equivalence: equality up to a unit-modulus global phase. -/
def PhaseEquiv (ψ φ : PureState E) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ (ψ : E) = z • (φ : E)

@[refl]
theorem PhaseEquiv.refl (ψ : PureState E) : PhaseEquiv ψ ψ :=
  ⟨1, norm_one, (one_smul ℂ (ψ : E)).symm⟩

theorem PhaseEquiv.of_phase (ψ : PureState E) (z : ℂ) (hz : ‖z‖ = 1) :
    PhaseEquiv (ψ.phase z hz) ψ :=
  ⟨z, hz, rfl⟩

@[symm]
theorem PhaseEquiv.symm {ψ φ : PureState E} (h : PhaseEquiv ψ φ) : PhaseEquiv φ ψ := by
  rcases h with ⟨z, hz, hψ⟩
  refine ⟨(starRingEnd ℂ) z, by simpa using hz, ?_⟩
  have hconj : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  rw [hψ, smul_smul, hconj, one_smul]

@[trans]
theorem PhaseEquiv.trans {ψ φ χ : PureState E}
    (h₁ : PhaseEquiv ψ φ) (h₂ : PhaseEquiv φ χ) : PhaseEquiv ψ χ := by
  rcases h₁ with ⟨z₁, hz₁, hψ⟩
  rcases h₂ with ⟨z₂, hz₂, hφ⟩
  refine ⟨z₁ * z₂, by rw [norm_mul, hz₁, hz₂, mul_one], ?_⟩
  rw [hψ, hφ, smul_smul]

theorem phaseEquiv_equivalence : Equivalence (@PhaseEquiv E _ _) :=
  ⟨PhaseEquiv.refl, PhaseEquiv.symm, PhaseEquiv.trans⟩

/-- The setoid identifying normalized vectors that differ by a global phase. -/
instance phaseSetoid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Setoid (PureState E) where
  r := PhaseEquiv
  iseqv := phaseEquiv_equivalence

/-- Phase-equivalent pure states have identical target measurement weights
for every continuous linear operator `P`. -/
theorem PhaseEquiv.successWeight_eq {ψ φ : PureState E} (h : PhaseEquiv ψ φ)
    (P : E →L[ℂ] E) :
    QFixLean.successWeight P (ψ : E) = QFixLean.successWeight P (φ : E) := by
  rcases h with ⟨z, hz, hψ⟩
  rw [hψ, QFixLean.successWeight_phase P hz]

/-- Phase-equivalent pure states have identical complementary measurement weights. -/
theorem PhaseEquiv.failureWeight_eq {ψ φ : PureState E} (h : PhaseEquiv ψ φ)
    (P : E →L[ℂ] E) :
    QFixLean.failureWeight P (ψ : E) = QFixLean.failureWeight P (φ : E) := by
  rcases h with ⟨z, hz, hψ⟩
  rw [hψ, QFixLean.failureWeight_phase P hz]

/-- Multiplying a pure state by a unit-modulus phase leaves its rank-one
density projection `|ψ⟩⟨ψ|` unchanged. -/
theorem PhaseEquiv.projection_eq {ψ φ : PureState E} (h : PhaseEquiv ψ φ) :
    ψ.projection = φ.projection := by
  rcases h with ⟨z, hz, hψ⟩
  have hconj : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  ext v
  simp only [PureState.projection_apply, hψ, inner_smul_left, smul_smul]
  rw [show ((starRingEnd ℂ) z * inner ℂ (φ : E) v) * z =
      (z * (starRingEnd ℂ) z) * inner ℂ (φ : E) v by ring, hconj, one_mul]

@[simp]
theorem projection_phase (ψ : PureState E) (z : ℂ) (hz : ‖z‖ = 1) :
    (ψ.phase z hz).projection = ψ.projection :=
  (PhaseEquiv.of_phase ψ z hz).projection_eq

/-- Two normalized pure states have the same rank-one density projection `|ψ⟩⟨ψ|`
if and only if they differ by a unit-modulus global phase. -/
theorem phaseEquiv_iff_projection_eq {ψ φ : PureState E} :
    PhaseEquiv ψ φ ↔ ψ.projection = φ.projection := by
  constructor
  · exact PhaseEquiv.projection_eq
  · intro hproj
    let z : ℂ := inner ℂ (φ : E) (ψ : E)
    have hvec : (ψ : E) = z • (φ : E) := by
      calc
        (ψ : E) = ψ.projection (ψ : E) := ψ.projection_self.symm
        _ = φ.projection (ψ : E) := by rw [hproj]
        _ = z • (φ : E) := φ.projection_apply (ψ : E)
    have hz : ‖z‖ = 1 := by
      have hn : ‖(ψ : E)‖ = ‖z • (φ : E)‖ := congrArg norm hvec
      rw [ψ.normalized, norm_smul, φ.normalized, mul_one] at hn
      exact hn.symm
    exact ⟨z, hz, hvec⟩

variable [CompleteSpace E]

/-- Unitary evolution preserves global-phase equivalence. -/
theorem PhaseEquiv.map {ψ φ : PureState E} (h : PhaseEquiv ψ φ)
    (U : unitary (E →L[ℂ] E)) :
    PhaseEquiv (PureState.map U ψ) (PureState.map U φ) := by
  rcases h with ⟨z, hz, hψ⟩
  refine ⟨z, hz, ?_⟩
  change (U : E →L[ℂ] E) (ψ : E) = z • (U : E →L[ℂ] E) (φ : E)
  rw [hψ, map_smul]

end PureState

/-- Projective pure states (rays in Hilbert space), obtained by quotienting
normalized vectors by unit-modulus global phases. -/
abbrev ProjectiveState (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Quotient (PureState.phaseSetoid E)

namespace ProjectiveState

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Project a normalized vector to its physical ray. -/
def mk (ψ : PureState E) : ProjectiveState E := Quotient.mk _ ψ

/-- Two projective states coincide iff their representatives are phase-equivalent. -/
theorem mk_eq_mk_iff {ψ φ : PureState E} :
    mk ψ = mk φ ↔ PureState.PhaseEquiv ψ φ :=
  Quotient.eq

/-- Projective Born weight is well-defined on physical rays. -/
def successWeight (P : E →L[ℂ] E) : ProjectiveState E → ℝ :=
  Quotient.lift (fun ψ : PureState E => QFixLean.successWeight P (ψ : E))
    (fun _ _ h => h.successWeight_eq P)

def failureWeight (P : E →L[ℂ] E) : ProjectiveState E → ℝ :=
  Quotient.lift (fun ψ : PureState E => QFixLean.failureWeight P (ψ : E))
    (fun _ _ h => h.failureWeight_eq P)

@[simp]
theorem successWeight_mk (P : E →L[ℂ] E) (ψ : PureState E) :
    successWeight P (mk ψ) = QFixLean.successWeight P (ψ : E) := rfl

@[simp]
theorem failureWeight_mk (P : E →L[ℂ] E) (ψ : PureState E) :
    failureWeight P (mk ψ) = QFixLean.failureWeight P (ψ : E) := rfl

/-- Every physical ray uniquely determines its rank-one density projection `|ψ⟩⟨ψ|`. -/
def densityProjection : ProjectiveState E → (E →L[ℂ] E) :=
  Quotient.lift PureState.projection (fun _ _ h => h.projection_eq)

@[simp]
theorem densityProjection_mk (ψ : PureState E) :
    densityProjection (mk ψ) = ψ.projection := rfl

theorem densityProjection_injective :
    Function.Injective (densityProjection (E := E)) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.ind with | _ ψ =>
  induction q₂ using Quotient.ind with | _ φ =>
  exact Quotient.sound (PureState.phaseEquiv_iff_projection_eq.mpr h)

end ProjectiveState

end
end QFixLean
