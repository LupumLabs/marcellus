import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery.Physical

/-! Tensor RT degree, common source and whole-side admission on the split parent. -/

open Polynomial
open scoped Polynomial.Bivariate

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery

open PhysicalData
open PolynomialCauchy (separateDegreeLE)
open TargetGap (Child)

noncomputable section

private def tensorCoefficients (m n : ℕ) : Submodule ℝ ℝ[X][Y] where
  carrier := {p | separateDegreeLE p m n}
  zero_mem' := by simp [separateDegreeLE]
  add_mem' := by
    intro p q hp hq i j outside
    simp [coeff_add, hp i j outside, hq i j outside]
  smul_mem' := by
    intro r p hp i j outside
    simp [coeff_smul, hp i j outside]

private instance (m n : ℕ) : FiniteDimensional ℝ (tensorCoefficients m n) := by
  let coordinates : tensorCoefficients m n →ₗ[ℝ] (Fin (m + 1) → Fin (n + 1) → ℝ) :=
    { toFun := fun p i j => (p.val.coeff j).coeff i
      map_add' := by intro p q; ext i j; simp [coeff_add]
      map_smul' := by intro r p; ext i j; simp [coeff_smul] }
  refine FiniteDimensional.of_injective coordinates ?_
  intro p q same
  apply Subtype.ext
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro i
  by_cases outside : m < i ∨ n < j
  · exact (p.property i j outside).trans (q.property i j outside).symm
  · exact congrFun (congrFun same ⟨i, by omega⟩) ⟨j, by omega⟩

private def tensorPieces (k : ℕ) : Submodule ℝ Pieces :=
  Submodule.pi Set.univ (fun _ => (tensorCoefficients (k + 1) k).prod
    (tensorCoefficients k (k + 1)))

private instance (k : ℕ) : FiniteDimensional ℝ (tensorPieces k) := by
  let coordinates : tensorPieces k →ₗ[ℝ]
      (Child → tensorCoefficients (k + 1) k × tensorCoefficients k (k + 1)) :=
    { toFun := fun p c => ⟨⟨(p.val c).1, (p.property c (Set.mem_univ c)).1⟩,
        ⟨(p.val c).2, (p.property c (Set.mem_univ c)).2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective coordinates ?_
  intro p q same
  exact Subtype.ext (funext fun c => Prod.ext
    (congrArg (fun v => (v c).1.val) same) (congrArg (fun v => (v c).2.val) same))

private def commonSource (k : ℕ) : Submodule ℝ (Child → ℝ[X][Y]) :=
  LinearMap.range (LinearMap.pi fun _ => (tensorCoefficients k k).subtype)

private def wholeSide (k : ℕ) : Polynomial.degreeLT ℝ (k + 1) →ₗ[ℝ] HalfTrace where
  toFun p _ t := p.val.eval t.val
  map_add' := by intro p q; ext j t; simp
  map_smul' := by intro r p; ext j t; simp

/-- Each unaffected side comes from one whole polynomial. The affected sides
retain independent halves. The four physical divergences share one polynomial. -/
def admittedRT (k : ℕ) (affected : Set Side) : Submodule ℝ Pieces :=
  tensorPieces k ⊓ conforming ⊓
    ((commonSource k).prod (Submodule.pi affectedᶜ fun _ => LinearMap.range (wholeSide k))).comap
      retainedData

instance (k : ℕ) (affected : Set Side) : FiniteDimensional ℝ (admittedRT k affected) :=
  FiniteDimensional.of_injective (Submodule.inclusion (show admittedRT k affected ≤
    tensorPieces k from fun _ h => h.1.1))
    (Submodule.inclusion_injective _)

theorem admittedRT_le_conforming (k : ℕ) (affected : Set Side) :
    admittedRT k affected ≤ conforming :=
  fun _ h => h.1.2

/-- Physical recovery preserves all admitted parent data, with a factor-one
change bound measured against the closed conforming-gradient space. -/
theorem admittedRT_recovery (k : ℕ) (affected : Set Side) (p : admittedRT k affected) :
    let recovered := Physical.recover (admittedRT k affected) p
    retainedData (recovered : Pieces) = retainedData (p : Pieces) ∧
      ‖physicalField (p : Pieces) - physicalField (recovered : Pieces)‖ ≤
        Metric.infDist (physicalField (p : Pieces))
          (TargetGap.conformingGradients.topologicalClosure : Set TargetGap.Field) :=
  ⟨Physical.recover_data _ p,
    Physical.recover_le_gradientDistance _ (admittedRT_le_conforming k affected) p⟩

theorem centralMode_admittedRT (k : ℕ) (affected : Set Side) :
    Physical.centralMode ∈ admittedRT k affected := by
  refine ⟨⟨?_, Physical.centralMode_conforming⟩, ?_⟩
  · intro c _
    change separateDegreeLE (Physical.centralMode c).1 (k + 1) k ∧
      separateDegreeLE (Physical.centralMode c).2 k (k + 1)
    constructor
    · intro i j outside
      by_cases hj : j = 0
      · subst j
        have hi0 : i ≠ 0 := by omega
        have hi1 : i ≠ 1 := by omega
        simp only [Physical.centralMode, coeff_add, coeff_C, coeff_C_mul_X,
          if_true, if_neg hi0, if_neg hi1, add_zero]
      · simp [Physical.centralMode, coeff_C, hj]
    · intro i j outside
      rcases outside with hi | hj
      · have hi0 : i ≠ 0 := by omega
        simp only [Physical.centralMode, CC, coeff_sub, coeff_C_mul_X, coeff_C]
        split_ifs <;> simp [coeff_C, hi0]
      · have hj0 : j ≠ 0 := by omega
        have hj1 : j ≠ 1 := by omega
        simp only [Physical.centralMode, CC, coeff_sub, coeff_C_mul_X, coeff_C, if_neg hj0,
          if_neg hj1, sub_self, coeff_zero]
  · change retainedData Physical.centralMode ∈
      (commonSource k).prod (Submodule.pi affectedᶜ fun _ => LinearMap.range (wholeSide k))
    rw [Physical.centralMode_data_zero]
    exact Submodule.zero_mem _

/-- At every order and layout, one admissible physical target with zero data
has positive mismatch if the target-dependent recovery term is omitted. -/
theorem admittedRT_target_counterexample (k : ℕ) (affected : Set Side) :
    let S := admittedRT k affected
    let q := physicalField Physical.centralMode
    (targetRecovery (Physical.fieldData S) 0 q : TargetGap.Field) = q ∧
      0 < ‖q - physicalField (Physical.recover S 0 : Pieces)‖ :=
  Physical.centralMode_recovery_counterexample _ (centralMode_admittedRT k affected)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery
