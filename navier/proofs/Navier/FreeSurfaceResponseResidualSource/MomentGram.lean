import Navier.FreeSurfaceResponseResidualSource.MomentTraversal
import Navier.FreeSurfaceResponse.ResidualTensor
import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual flattened coefficient arrays and triangular pair weights form
the complete signed tensor Gram contraction. Nonnegativity is derived for the
whole completed moment; coefficients retain their arbitrary stored meaning. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.MomentGram

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual MomentContraction MomentTraversal
open Navier.FreeSurfaceResponse ResidualScaling ResidualTensor

noncomputable section

/-- The actual spatial widths are 12, 10, and 1. The quotient is the time
row, and the remainder is the spatial slot, exactly as in residual_coefficient. -/
def indexEquiv (channel : Usize) :
    Fin (coefficientCount channel) ≃ Fin 3 × Fin (spatialSize channel) :=
  finProdFinEquiv.symm

def flatten (channel : Usize) (time : Fin 3) (power : Fin (spatialSize channel)) :
    Fin (coefficientCount channel) := (indexEquiv channel).symm (time, power)

theorem indexEquiv_time (channel : Usize) (index : Fin (coefficientCount channel)) :
    ((indexEquiv channel index).1).val = index.val / spatialSize channel := rfl

theorem indexEquiv_power (channel : Usize) (index : Fin (coefficientCount channel)) :
    ((indexEquiv channel index).2).val = index.val % spatialSize channel := rfl

theorem flatten_value (channel : Usize) (time : Fin 3) (power : Fin (spatialSize channel)) :
    (flatten channel time power).val = power.val + spatialSize channel * time.val := rfl

theorem indexEquiv_flatten (channel : Usize) (time : Fin 3) (power : Fin (spatialSize channel)) :
    indexEquiv channel (flatten channel time power) = (time, power) :=
  (indexEquiv channel).apply_symm_apply _

theorem flatten_indexEquiv (channel : Usize) (index : Fin (coefficientCount channel)) :
    flatten channel (indexEquiv channel index).1 (indexEquiv channel index).2 = index :=
  (indexEquiv channel).symm_apply_apply _

theorem flatten_div (channel : Usize) (time : Fin 3) (power : Fin (spatialSize channel)) :
    (flatten channel time power).val / spatialSize channel = time.val := by
  have same := congrArg (fun pair : Fin 3 × Fin (spatialSize channel) => pair.1.val)
    (indexEquiv_flatten channel time power)
  simpa only [indexEquiv_time] using same

theorem flatten_mod (channel : Usize) (time : Fin 3) (power : Fin (spatialSize channel)) :
    (flatten channel time power).val % spatialSize channel = power.val := by
  have same := congrArg (fun pair : Fin 3 × Fin (spatialSize channel) => pair.2.val)
    (indexEquiv_flatten channel time power)
  simpa only [indexEquiv_power] using same

private def indexWord (channel : Usize) (index : Fin (coefficientCount channel)) : Usize :=
  Usize.ofNatCore index.val (by
    have := coefficientCount_bounds channel
    have := index.isLt
    scalar_tac)

private theorem indexWord_value (channel : Usize) (index : Fin (coefficientCount channel)) :
    (indexWord channel index).val = index.val := by
  simp only [indexWord, Usize.ofNatCore_val_eq]

private theorem indexWord_injective (channel : Usize) : Function.Injective (indexWord channel) := by
  intro first second same
  apply Fin.ext
  have equal := congrArg (fun word : Usize => word.val) same
  simpa only [indexWord_value] using equal

def storedCoefficients (workspace : Workspace) (channel : Usize)
    (time : Fin 3) (power : Fin (spatialSize channel)) : ℤ :=
  SignedArithmetic.denote (coefficient workspace channel (flatten channel time power))

theorem storedCoefficients_call (workspace : Workspace) (channel : Usize)
    (channel_bound : channel.val < 3) (time : Fin 3) (power : Fin (spatialSize channel)) :
    residual_coefficient workspace channel (indexWord channel (flatten channel time power))
      ⦃ returned => SignedArithmetic.denote returned = storedCoefficients workspace channel time power ⦄ := by
  have bound : (indexWord channel (flatten channel time power)).val < coefficientCount channel := by
    rw [indexWord_value]
    exact (flatten channel time power).isLt
  rw [residual_coefficient_call workspace channel _ channel_bound bound, spec_ok]
  rfl

def flatDenominator (channel : Usize) (first second : Fin (coefficientCount channel)) : Nat :=
  (first.val / spatialSize channel + second.val / spatialSize channel + 1) *
    (first.val % spatialSize channel + second.val % spatialSize channel + 1)

theorem flatDenominator_source (channel : Usize) (first second : Fin (coefficientCount channel)) :
    flatDenominator channel first second =
      pairDenominator channel (indexWord channel first) (indexWord channel second) := by
  simp only [flatDenominator, pairDenominator, indexWord_value]

theorem flatDenominator_tensor (channel : Usize) (first second : Fin (coefficientCount channel)) :
    flatDenominator channel first second =
      denominator (indexEquiv channel first).1 (indexEquiv channel second).1
        (indexEquiv channel first).2 (indexEquiv channel second).2 := rfl

theorem flatDenominator_symmetric (channel : Usize) (first second : Fin (coefficientCount channel)) :
    flatDenominator channel first second = flatDenominator channel second first := by
  unfold flatDenominator
  congr 1 <;> omega

theorem flatDenominator_divides (channel : Usize) (first second : Fin (coefficientCount channel)) :
    flatDenominator channel first second ∣ momentScale := by
  rw [flatDenominator_tensor]
  exact denominator_divides (spatialSize_bounds channel).2 _ _ _ _

def flatKernel (workspace : Workspace) (channel : Usize)
    (first second : Fin (coefficientCount channel)) : ℤ :=
  ((momentScale / flatDenominator channel first second : Nat) : ℤ) *
    SignedArithmetic.denote (coefficient workspace channel first) *
    SignedArithmetic.denote (coefficient workspace channel second)

theorem flatKernel_symmetric (workspace : Workspace) (channel : Usize)
    (first second : Fin (coefficientCount channel)) :
    flatKernel workspace channel first second = flatKernel workspace channel second first := by
  unfold flatKernel
  rw [flatDenominator_symmetric channel first second]
  ring

theorem pairTerm_kernel (workspace : Workspace) (channel : Usize)
    (first second : Fin (coefficientCount channel)) :
    pairTerm workspace channel first second =
      (if first = second then 1 else 2) * flatKernel workspace channel first second := by
  change (pairWeight channel (indexWord channel first) (indexWord channel second) : ℤ) *
    SignedArithmetic.denote (coefficient workspace channel first) *
    SignedArithmetic.denote (coefficient workspace channel second) = _
  rw [pairWeight, ← flatDenominator_source]
  by_cases same : first = second
  · subst second
    simp only [↓reduceIte, Nat.mul_one, one_mul, flatKernel, momentScale]
  · have distinct : indexWord channel first ≠ indexWord channel second := fun equal =>
      same (indexWord_injective channel equal)
    simp only [if_neg same, if_neg distinct, Nat.cast_mul, Nat.cast_ofNat, flatKernel, momentScale]
    ring

theorem pairTerm_symmetric (workspace : Workspace) (channel : Usize)
    (first second : Fin (coefficientCount channel)) :
    pairTerm workspace channel first second = pairTerm workspace channel second first := by
  rw [pairTerm_kernel, pairTerm_kernel, flatKernel_symmetric workspace channel first second]
  simp only [eq_comm]

/-- Reindexing uses the full finite equivalence, with no sampled indices. -/
theorem sum_reindex (channel : Usize) (term : Fin (coefficientCount channel) → ℤ) :
    (∑ index, term index) = ∑ time, ∑ power, term (flatten channel time power) := by
  rw [← (indexEquiv channel).symm.sum_comp term]
  exact Fintype.sum_prod_type _

theorem flatKernel_flatten (workspace : Workspace) (channel : Usize)
    (first_time second_time : Fin 3) (first_power second_power : Fin (spatialSize channel)) :
    flatKernel workspace channel (flatten channel first_time first_power)
      (flatten channel second_time second_power) =
      ((momentScale / denominator first_time second_time first_power second_power : Nat) : ℤ) *
        storedCoefficients workspace channel first_time first_power *
        storedCoefficients workspace channel second_time second_power := by
  simp only [flatKernel, flatDenominator, flatten_div, flatten_mod, denominator, storedCoefficients]

theorem flatKernel_sum_integerMoment (workspace : Workspace) (channel : Usize) :
    (∑ first, ∑ second, flatKernel workspace channel first second) =
      integerMoment (storedCoefficients workspace channel) := by
  rw [sum_reindex channel]
  simp_rw [sum_reindex channel, flatKernel_flatten]
  unfold integerMoment
  apply Finset.sum_congr rfl
  intro time _
  rw [Finset.sum_comm]

/-- One diagonal term and both signed cross terms are retained. -/
theorem triangular_multiplicity {n : Nat} (term : Fin n → Fin n → ℤ)
    (symmetric : ∀ first second, term first second = term second first) :
    triangularTotal (fun first second => (if first = second then 1 else 2) * term first second) =
      ∑ first, ∑ second, term first second := by
  classical
  have pointwise (first second : Fin n) :
      (if first.val ≤ second.val then (if first = second then 1 else 2) * term first second else 0) =
        (if first = second then term first first else 0) +
          2 * (if first < second then term first second else 0) := by
    by_cases same : first = second
    · subst second
      simp only [le_refl, ↓reduceIte, one_mul, lt_self_iff_false, mul_zero, add_zero]
    · have distinct : first.val ≠ second.val := fun equal => same (Fin.ext equal)
      simp only [if_neg same]
      split_ifs <;> first | rfl | omega
  rw [triangularTotal_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [pointwise]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact (sum_triangular term symmetric).symm

theorem triangularTotal_integerMoment (workspace : Workspace) (channel : Usize) :
    triangularTotal (pairTerm workspace channel) = integerMoment (storedCoefficients workspace channel) := by
  have terms : pairTerm workspace channel =
      fun first second => (if first = second then 1 else 2) * flatKernel workspace channel first second := by
    funext first second
    exact pairTerm_kernel workspace channel first second
  rw [terms, triangular_multiplicity _ (flatKernel_symmetric workspace channel)]
  exact flatKernel_sum_integerMoment workspace channel

theorem triangularTotal_nonnegative (workspace : Workspace) (channel : Usize) :
    0 ≤ triangularTotal (pairTerm workspace channel) := by
  rw [triangularTotal_integerMoment]
  exact integerMoment_nonnegative (spatialSize_bounds channel).2 _

theorem triangularTotal_meaning (workspace : Workspace) (channel : Usize) :
    (triangularTotal (pairTerm workspace channel) : ℚ) / (momentScale : ℚ) =
      ResidualMoments.tensorGram (fun time power => (storedCoefficients workspace channel time power : ℚ)) := by
  rw [triangularTotal_integerMoment]
  exact integerMoment_meaning (spatialSize_bounds channel).2 _

theorem triangularTotal_scaled_meaning (workspace : Workspace) (channel : Usize) (divisor : ℚ) :
    ResidualMoments.tensorGram (fun time power => (storedCoefficients workspace channel time power : ℚ) / divisor) =
      (triangularTotal (pairTerm workspace channel) : ℚ) / ((momentScale : ℚ) * divisor^2) := by
  rw [triangularTotal_integerMoment]
  exact integerMoment_scaled_meaning (spatialSize_bounds channel).2 _ divisor

theorem completed_integerMoment (state : State) (complete : Completed state)
    (channel : Usize) (bound : channel.val < 3) :
    SignedArithmetic.denote (momentAt state.workspace.moments channel bound) =
      integerMoment (storedCoefficients state.workspace channel) := by
  rw [complete.sums, triangularTotal_integerMoment]

theorem completed_nonnegative (state : State) (complete : Completed state)
    (channel : Usize) (bound : channel.val < 3) :
    0 ≤ SignedArithmetic.denote (momentAt state.workspace.moments channel bound) := by
  rw [complete.sums]
  exact triangularTotal_nonnegative state.workspace channel

theorem completed_meaning (state : State) (complete : Completed state)
    (channel : Usize) (bound : channel.val < 3) :
    (SignedArithmetic.denote (momentAt state.workspace.moments channel bound) : ℚ) / (momentScale : ℚ) =
      ResidualMoments.tensorGram (fun time power => (storedCoefficients state.workspace channel time power : ℚ)) := by
  rw [complete.sums]
  exact triangularTotal_meaning state.workspace channel

theorem completed_scaled_meaning (state : State) (complete : Completed state)
    (channel : Usize) (bound : channel.val < 3) (divisor : ℚ) :
    ResidualMoments.tensorGram (fun time power => (storedCoefficients state.workspace channel time power : ℚ) / divisor) =
      (SignedArithmetic.denote (momentAt state.workspace.moments channel bound) : ℚ) /
        ((momentScale : ℚ) * divisor^2) := by
  rw [complete.sums]
  exact triangularTotal_scaled_meaning state.workspace channel divisor

end
end Navier.FreeSurfaceResponseResidualSource.MomentGram
