import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalLaw

/-! # A quantitative restriction from a missing leader

Test the whole sender star. The net charge controls the receiver
response at a root. A second bound from the derivative on the
receiver ray remains useful even for nearly neutral arrays.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalLimit

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointDoseBalance JointMixedStar
open JointDoseSign (signed)
open JointSignalLaw Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i j : Fin n} {x v : Space} {k : Axis}

variable [NeZero n]

def error (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (m : ℕ) :=
  2 * margin p q j (m+n+2) x univ

def width (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (m : ℕ) :=
  gap p x * |(J p q x).det| + 3 * n * error p q j x m

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (m : ℕ) :
    0 ≤ error p q j x m :=
  mul_nonneg (by norm_num) (JointBatchResponse.nonneg ..)

theorem all (no : ¬ SignalAt p q j x k m) (i : Fin n) :
    |signed p q j k x i| ≤ error p q j x m := by
  by_cases e : i = j
  · rw [e,site,sub_self,mul_zero,abs_zero]
    exact nonneg ..
  let a : ↥(senders j) := ⟨i,mem_erase.mpr ⟨e,mem_univ _⟩⟩
  have many : n ≤ (univ : Finset ↥(senders j)).card+3 := by
    rw [card_univ,Fintype.card_coe,JointMixedStar.count]
    omega
  change |signed p q j k x a.val| ≤ 2 * margin p q j (m+n+2) x univ
  exact blank no many (mem_univ a)

theorem net (root : Equilibrium p q x) (no : ¬ SignalAt p q j x k m) :
    |∑ i, q i| * |radial p q j k x| ≤ width p q j x m := by
  have e := JointDoseBalance.total p q j k x
  rw [JointDoseSecant.column,root.2,map_zero,sub_zero,hub] at e
  rw [← abs_mul,← e]
  have nn := nonneg p q j x m
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ => all no a.val).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,JointMixedStar.count,width]
  have low : ((n-1:ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  linarith only [mul_nonneg (gap_pos root.1).le (abs_nonneg (J p q x).det),
    mul_le_mul_of_nonneg_right low nn,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) nn]

theorem gradient (off : ∀ i, x ≠ p i) (no : ¬ SignalAt p q j x k m) (v : Space) :
    |mass p q x * read (J p q x) k v - 3 * ⟪moment p q x,v⟫ * radial p q j k x| ≤
      width p q j x m * ‖v‖ := by
  have gp := gap_pos off
  have one (i : Fin n) : |signed p q j k x i * ⟪ray p x i,v⟫| ≤
      error p q j x m * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul (all no i) ((abs_real_inner_le_norm ..).trans
      (mul_le_of_le_one_left (norm_nonneg _) (unit off i))) (abs_nonneg _) (nonneg ..)
  have high := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => one i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at high
  rw [law off]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,abs_of_pos gp,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),width]
  linarith only [high,mul_le_mul_of_nonneg_left (coord_le k v)
    (mul_nonneg gp.le (abs_nonneg (J p q x).det))]

def shear (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  mass p q x - 3*⟪moment p q x,kernel p j x⟫

theorem hub_error (off : ∀ i, x ≠ p i) (no : ¬ SignalAt p q j x k m) :
    dist x (p j)^2 * |shear p q j x| * |radial p q j k x| ≤ width p q j x m := by
  have e := gradient off no (kernel p j x)
  change |mass p q x * radial p q j k x - _| ≤ _ at e
  rw [← sub_mul,abs_mul] at e
  rw [mul_assoc,shear]
  refine (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,norm_kernel off,mul_one]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalLimit
