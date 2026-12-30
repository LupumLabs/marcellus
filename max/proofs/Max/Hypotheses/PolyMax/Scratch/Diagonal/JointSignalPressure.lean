import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalField

/-! # A large original force requires two sources at that scale

The price of a close pair is weighted by both charges.
No lower bound on any individual charge is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalPressure

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointDoseBalance (radial)
open JointSignalField Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l c : Fin n}
  {x v : Space} {k : Axis} {A B D P R t : ℝ} {E : Labels n}

def Separated (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) :=
  ∀ i l, i ≠ l → |q i| + |q l| ≤ B * dist (p i) (p l)^2

theorem source (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) :
    ‖weight p q x i • (x-p i)‖ = pull p q x i := by
  have hp := dist_pos.mpr (off i)
  rw [norm_smul,Real.norm_eq_abs,weight,abs_div,abs_pow,abs_of_pos hp,← dist_eq_norm,pull]
  field_simp

theorem multiply (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) :
    pull p q x i * dist x (p i)^2 = |q i| := by
  rw [pull,div_mul_cancel₀ _ (sq_pos_of_pos (dist_pos.mpr (off i))).ne']

variable (root : Equilibrium p q x)
include root

theorem balance (i : Fin n) : pull p q x i ≤ ∑ l ∈ univ.erase i, pull p q x l := by
  have eq := root.2
  rw [field,← add_sum_erase _ _ (mem_univ i),add_eq_zero_iff_eq_neg] at eq
  rw [← source root.1,eq,norm_neg]
  exact (norm_sum_le ..).trans_eq (sum_congr rfl fun l _ => source root.1 q l)

theorem other (live : q i ≠ 0) :
    ∃ l, i ≠ l ∧ pull p q x i ≤ n * pull p q x l := by
  have low := balance root i
  have ne : (univ.erase i).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at low
    exact (pos_pull root.1 live).not_ge low
  obtain ⟨l,hl,top⟩ := exists_max_image _ (pull p q x) ne
  refine ⟨l,(mem_erase.mp hl).1.symm,low.trans ((sum_le_sum top).trans ?_)⟩
  rw [sum_const,nsmul_eq_mul]
  have le : (univ.erase i).card ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (nn_pull ..)

theorem pair (live : q i ≠ 0) :
    ∃ l, i ≠ l ∧ pull p q x i ≤ n * pull p q x l ∧
      pull p q x i * dist (p i) (p l)^2 ≤ 2*n*(|q i|+|q l|) := by
  obtain ⟨l,ne,le⟩ := other root live
  have sq : dist (p i) (p l)^2 ≤ 2*(dist x (p i)^2 + dist x (p l)^2) := by
    have h := dist_triangle (p i) x (p l)
    rw [dist_comm (p i) x] at h
    refine (pow_le_pow_left₀ dist_nonneg h 2).trans ?_
    nlinarith only [sq_nonneg (dist x (p i) - dist x (p l))]
  have hl := mul_le_mul_of_nonneg_right le (sq_nonneg (dist x (p l)))
  rw [mul_assoc,multiply root.1] at hl
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  refine ⟨l,ne,le,(mul_le_mul_of_nonneg_left sq (nn_pull ..)).trans ?_⟩
  linarith only [hl,multiply root.1 q i,mul_le_mul_of_nonneg_right hn (abs_nonneg (q i))]

theorem cap (r : Ready p q) (well : Separated p q B) : Cap p q x (2*n*B) := by
  intro i
  obtain ⟨l,ne,_,bound⟩ := pair root (r.prepared.active i)
  have hp : 0 < dist (p i) (p l)^2 := sq_pos_of_pos (dist_pos.mpr (r.good.good.injective.ne ne))
  apply le_of_mul_le_mul_right _ hp
  exact bound.trans ((mul_le_mul_of_nonneg_left (well i l ne)
    (show (0:ℝ) ≤ 2*n by positivity)).trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalPressure
