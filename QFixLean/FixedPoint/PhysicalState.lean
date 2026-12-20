module

public import QFixLean.Basic.PhaseEquiv
public import QFixLean.FixedPoint.Correctness

/-!
# Physical state identity between P14 and P24 executions

P14 and P24 define generalized phase iterates that differ by an exact sign
`(-1)^ℓ` after `ℓ` steps (`ExplicitPhases.p14Search_eq_phase`). Using the
ray and rank-one density-projection characterization in `Basic.PhaseEquiv`,
both conventions produce the exact same physical quantum state: they are
phase-equivalent, define the same `ProjectiveState`, and have identical
rank-one density operators `|ψ⟩⟨ψ|`.
-/

@[expose] public section

namespace QFixLean.FixedPoint.ExplicitPhases

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (ψ₀ : PureState E) {P : E →L[ℂ] E} (hP : IsStarProjection P)

/-- P14 and P24 explicit-phase outputs differ only by the unit-modulus sign `(-1)^ℓ`,
so they are global-phase equivalent for all `ℓ` and `γ`. -/
theorem p14Search_phaseEquiv (ℓ : ℕ) (γ : ℝ) :
    PureState.PhaseEquiv (p14Search ψ₀ hP ℓ γ) (search ψ₀ hP ℓ γ) :=
  ⟨(-1 : ℂ) ^ ℓ, by simp, p14Search_eq_phase ψ₀ hP ℓ γ⟩

/-- P14 and P24 outputs represent the exact same physical ray in `ProjectiveState E`. -/
theorem p14Search_projectiveState_eq (ℓ : ℕ) (γ : ℝ) :
    ProjectiveState.mk (p14Search ψ₀ hP ℓ γ) =
      ProjectiveState.mk (search ψ₀ hP ℓ γ) :=
  ProjectiveState.mk_eq_mk_iff.mpr (p14Search_phaseEquiv ψ₀ hP ℓ γ)

/-- P14 and P24 outputs have identical rank-one density projections `|ψ⟩⟨ψ|`. -/
theorem p14Search_projection_eq (ℓ : ℕ) (γ : ℝ) :
    (p14Search ψ₀ hP ℓ γ).projection = (search ψ₀ hP ℓ γ).projection :=
  (p14Search_phaseEquiv ψ₀ hP ℓ γ).projection_eq

theorem p14ParameterSearch_phaseEquiv (ℓ : ℕ) (δ : ℝ) :
    PureState.PhaseEquiv (p14ParameterSearch ψ₀ hP ℓ δ) (parameterSearch ψ₀ hP ℓ δ) :=
  p14Search_phaseEquiv ψ₀ hP ℓ _

theorem p14ParameterSearch_projection_eq (ℓ : ℕ) (δ : ℝ) :
    (p14ParameterSearch ψ₀ hP ℓ δ).projection =
      (parameterSearch ψ₀ hP ℓ δ).projection :=
  p14Search_projection_eq ψ₀ hP ℓ _

end
end QFixLean.FixedPoint.ExplicitPhases
