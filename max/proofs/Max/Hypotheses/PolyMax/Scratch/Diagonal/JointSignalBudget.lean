import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalLimit

/-! # Eliminate the receiver response on a visible no-signal row

Both terms in the load have charge units. The moment retains
signed cancellation, and the test needs no lower bound on the
absolute value of the total charge.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalBudget

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointDoseBalance JointMixedStar
open JointDoseSign (signed)
open JointSignalLaw JointSignalLimit Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i j : Fin n} {x v : Space} {k : Axis}

variable [NeZero n]

def load (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  |∑ i, q i| + dist x (p j)^2 * |shear p q j x|

def budget (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  tol (n+1)*(gap p x*slope p q x+3*n*JointBatchScale.mass p q j x univ)

theorem multiply (a n : ℕ) : 2*tol (a+n+2) = tol a * tol (n+1) := by
  rw [show a+n+2 = a+(n+1)+1 by omega,JointOrderPivot.half]
  simp only [tol,pow_add,mul_inv]
  ring

theorem size (off : ∀ i, x ≠ p i)
    (quiet : |(J p q x).det| ≤ tol (m+n+1)*slope p q x^3) (j : Fin n) :
    width p q j x m ≤ tol m*slope p q x^2*budget p q j x := by
  have eq : tol (m+n+1) = tol m*tol (n+1) := by
    rw [show m+n+1 = m+(n+1) by omega]
    rw [tol,pow_add,mul_inv]
    rfl
  rw [eq] at quiet
  rw [width,JointSignalLimit.error,margin,← mul_assoc 2,← mul_assoc 2,multiply]
  refine (add_le_add (mul_le_mul_of_nonneg_left quiet (gap_pos off).le)
    (le_refl _)).trans_eq ?_
  unfold budget JointBatchScale.mass
  ring

omit [NeZero n] in
private theorem scalar {s a b c d e w t : ℝ}
    (ad : a*d ≤ 2*w) (low : t ≤ b) (upper : s*b ≤ w+c*d)
    (cost : w ≤ t*e) (tp : 0 < t) (ns : 0 ≤ s) (na : 0 ≤ a) (nc : 0 ≤ c) :
    s*a ≤ e*(a+2*c) := by
  apply le_of_mul_le_mul_left _ tp
  linarith only [mul_le_mul_of_nonneg_left low (mul_nonneg ns na),
    mul_le_mul_of_nonneg_left upper na,mul_le_mul_of_nonneg_left ad nc,
    mul_le_mul_of_nonneg_left cost (add_nonneg na (by positivity : 0 ≤ 2*c))]

theorem column (off : ∀ i, x ≠ p i) (no : ¬ SignalAt p q j x k m) (hv : ‖v‖ ≤ 1) :
    |mass p q x| * |read (J p q x) k v| ≤
      width p q j x m + 3*‖moment p q x‖ * |radial p q j k x| := by
  have nn : 0 ≤ width p q j x m := by
    have nn := JointSignalLimit.nonneg p q j x m
    have gp := gap_pos off
    unfold width
    positivity
  apply le_trans _ (add_le_add (mul_le_of_le_one_right nn hv)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm (moment p q x) v).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)) (by norm_num : (0:ℝ) ≤ 3)) (abs_nonneg _)))
  have h := (abs_sub_abs_le_abs_sub _ _).trans (gradient off no v)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)] at h
  linarith only [h]

theorem necessary (root : Equilibrium p q x) (sp : 0 < slope p q x)
    (quiet : |(J p q x).det| ≤ tol (m+n+1)*slope p q x^3)
    (no : ¬ SignalAt p q j x k m) (hv : ‖v‖ ≤ 1)
    (vis : tol m * slope p q x^2 ≤ |read (J p q x) k v|) :
    |mass p q x| * load p q j x ≤ budget p q j x * (load p q j x + 6*‖moment p q x‖) := by
  have hr : load p q j x * |radial p q j k x| ≤ 2 * width p q j x m := by
    rw [load,add_mul,two_mul]
    exact add_le_add (net root no) (hub_error root.1 no)
  rw [show 6*‖moment p q x‖ = 2*(3*‖moment p q x‖) by ring]
  exact scalar hr vis (column root.1 no hv) (size root.1 quiet j)
    (mul_pos (pos m) (pow_pos sp _)) (abs_nonneg _) (by unfold load; positivity) (by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalBudget
