import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-! # Heat observations under finite sequences of linear switches -/

namespace Mhd.SwitchedHeatObservation

open Matrix

variable {I J Action Owner : Type*} [Fintype I] [Fintype J]

def readHeat {Index : Type*} [Fintype Index] (Q : Matrix Index Index ℚ) (state : Index → ℚ) : ℚ :=
  state ⬝ᵥ (Q *ᵥ state)

theorem pullback_read {Index : Type*} [Fintype Index] (T Q : Matrix Index Index ℚ)
    (state : Index → ℚ) : readHeat (Tᵀ * Q * T) state = readHeat Q (T *ᵥ state) := by
  simp only [readHeat, ← mulVec_mulVec]
  rw [dotProduct_mulVec state Tᵀ, vecMul_transpose]

def afterSwitches {Index : Type*} [Fintype Index] (T : Action → Matrix Index Index ℚ)
    (state : Index → ℚ) (switches : List Action) : Index → ℚ :=
  switches.foldl (fun current action ↦ T action *ᵥ current) state

/-- Pullback closure preserves agreement under every shared finite switch sequence. -/
theorem agree_after_switches (T : Action → Matrix I I ℚ) (S : Action → Matrix J J ℚ)
    (A : Owner → Matrix I I ℚ) (B : Owner → Matrix J J ℚ)
    (observations : Submodule ℚ (Matrix I I ℚ × Matrix J J ℚ))
    (ownerForms : ∀ owner, (A owner, B owner) ∈ observations)
    (closed : ∀ action q, q ∈ observations →
      ((T action)ᵀ * q.1 * T action, (S action)ᵀ * q.2 * S action) ∈ observations)
    (x : I → ℚ) (y : J → ℚ)
    (same : ∀ q ∈ observations, readHeat q.1 x = readHeat q.2 y)
    (switches : List Action) (owner : Owner) :
    readHeat (A owner) (afterSwitches T x switches) = readHeat (B owner) (afterSwitches S y switches) := by
  induction switches generalizing x y with
  | nil => exact same _ (ownerForms owner)
  | cons action switches ih =>
    apply ih
    intro q hq
    simpa only [pullback_read] using same _ (closed action q hq)

private def pairedPullback (T : Matrix I I ℚ) (S : Matrix J J ℚ) :
    (Matrix I I ℚ × Matrix J J ℚ) →ₗ[ℚ] (Matrix I I ℚ × Matrix J J ℚ) where
  toFun q := (Tᵀ * q.1 * T, Sᵀ * q.2 * S)
  map_add' q p := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul, Prod.mk_add_mk]
  map_smul' c q := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul,
      Prod.smul_mk]

private def readDifference (x : I → ℚ) (y : J → ℚ) :
    (Matrix I I ℚ × Matrix J J ℚ) →ₗ[ℚ] ℚ where
  toFun q := readHeat q.1 x - readHeat q.2 y
  map_add' q p := by
    simp only [readHeat, Prod.fst_add, Prod.snd_add, add_mulVec, dotProduct_add]
    ring
  map_smul' c q := by
    simp only [readHeat, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_mulVec, dotProduct_smul,
      smul_sub]

/-- Owner forms and switched generators need only lie in the span of the supplied forms. -/
theorem agree_after_switches_of_generators (T : Action → Matrix I I ℚ) (S : Action → Matrix J J ℚ)
    (A : Owner → Matrix I I ℚ) (B : Owner → Matrix J J ℚ)
    (generators : Set (Matrix I I ℚ × Matrix J J ℚ))
    (ownerForms : ∀ owner, (A owner, B owner) ∈ Submodule.span ℚ generators)
    (closed : ∀ action q, q ∈ generators →
      ((T action)ᵀ * q.1 * T action, (S action)ᵀ * q.2 * S action) ∈ Submodule.span ℚ generators)
    (x : I → ℚ) (y : J → ℚ)
    (same : ∀ q ∈ generators, readHeat q.1 x = readHeat q.2 y)
    (switches : List Action) (owner : Owner) :
    readHeat (A owner) (afterSwitches T x switches) = readHeat (B owner) (afterSwitches S y switches) := by
  refine agree_after_switches T S A B (Submodule.span ℚ generators) ownerForms ?_ x y ?_ switches owner
  · intro action q hq
    have closesSpan : Submodule.span ℚ generators ≤
        (Submodule.span ℚ generators).comap (pairedPullback (T action) (S action)) :=
      Submodule.span_le.mpr fun p hp ↦ closed action p hp
    exact closesSpan hq
  · intro q hq
    have readsAgree : Submodule.span ℚ generators ≤ LinearMap.ker (readDifference x y) :=
      Submodule.span_le.mpr fun p hp ↦ sub_eq_zero.mpr (same p hp)
    exact sub_eq_zero.mp (readsAgree hq)

namespace DiagonalControl

private def scales : Fin 4 → ℚ := ![1 / 2, 1 / 3, 1 / 4, 1 / 5]
private def step (_ : Unit) : Matrix (Fin 4) (Fin 4) ℚ := diagonal scales
private def first : Fin 4 → ℚ := ![1, -1, 4, -5]
private def second : Fin 4 → ℚ := ![-1, 1, 4, -5]
private def ownerForm : Matrix (Fin 4) (Fin 4) ℚ := fun _ _ ↦ 1 / 4

private theorem owner_heat_eq (x : Fin 4 → ℚ) :
    readHeat ownerForm x = (∑ i, x i) ^ 2 / 4 := by
  simp only [readHeat, mulVec, dotProduct, ownerForm, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The probe and its complement are nonnegative shares of the total energy. -/
theorem owner_heat_shares :
    ownerForm.PosSemidef ∧ ((1 : Matrix (Fin 4) (Fin 4) ℚ) - ownerForm).PosSemidef := by
  have symmetric : ownerForm.IsHermitian := by
    change ownerFormᴴ = ownerForm
    ext i j
    simp [ownerForm]
  constructor
  · apply PosSemidef.of_dotProduct_mulVec_nonneg symmetric
    intro x
    rw [star_trivial]
    change 0 ≤ readHeat ownerForm x
    rw [owner_heat_eq]
    exact div_nonneg (sq_nonneg _) (by norm_num)
  · apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub symmetric)
    intro x
    rw [star_trivial, sub_mulVec, dotProduct_sub]
    change 0 ≤ readHeat 1 x - readHeat ownerForm x
    rw [owner_heat_eq, sub_nonneg, div_le_iff₀ (by norm_num : (0 : ℚ) < 4)]
    have bounded := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun _ ↦ (1 : ℚ))
    simpa [readHeat, one_mulVec, dotProduct, pow_two] using bounded

private theorem squares_after_switches (x y : Fin 4 → ℚ)
    (same : ∀ i, (x i) ^ 2 = (y i) ^ 2) (switches : List Unit) :
    ∀ i, (afterSwitches step x switches i) ^ 2 = (afterSwitches step y switches i) ^ 2 := by
  induction switches generalizing x y with
  | nil => exact same
  | cons action switches ih =>
    apply ih
    intro i
    simp only [step, mulVec_diagonal, mul_pow, same i]

theorem total_energy_agrees (switches : List Unit) :
    (∑ i, (afterSwitches step first switches i) ^ 2) =
      ∑ i, (afterSwitches step second switches i) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ squares_after_switches first second ?_ switches i
  intro k
  exact (by decide : ∀ j, (first j) ^ 2 = (second j) ^ 2) k

theorem delayed_owner_disagreement :
    readHeat ownerForm (afterSwitches step first []) = 1 / 4 ∧
    readHeat ownerForm (afterSwitches step second []) = 1 / 4 ∧
    readHeat ownerForm (afterSwitches step first [()]) = 1 / 144 ∧
    readHeat ownerForm (afterSwitches step second [()]) = 1 / 144 ∧
    readHeat ownerForm (afterSwitches step first [(), ()]) = 289 / 32400 ∧
    readHeat ownerForm (afterSwitches step second [(), ()]) = 4 / 2025 ∧
    readHeat ownerForm (afterSwitches step first [(), ()]) ≠
      readHeat ownerForm (afterSwitches step second [(), ()]) := by
  norm_num [readHeat, afterSwitches, step, scales, first, second, ownerForm, mulVec, dotProduct,
    Fin.sum_univ_four, diagonal_apply, cons_val_two, cons_val_three]

end DiagonalControl

/-- info: 'Mhd.SwitchedHeatObservation.agree_after_switches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agree_after_switches

/-- info: 'Mhd.SwitchedHeatObservation.agree_after_switches_of_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agree_after_switches_of_generators

/-- info: 'Mhd.SwitchedHeatObservation.DiagonalControl.owner_heat_shares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiagonalControl.owner_heat_shares

/-- info: 'Mhd.SwitchedHeatObservation.DiagonalControl.total_energy_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiagonalControl.total_energy_agrees

/-- info: 'Mhd.SwitchedHeatObservation.DiagonalControl.delayed_owner_disagreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiagonalControl.delayed_owner_disagreement

end Mhd.SwitchedHeatObservation
