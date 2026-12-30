import Max.Hypotheses.PolyMax.Challenge.Maximum
import Max.Hypotheses.PolyMax.Challenge.Bound

/-! # Polynomial growth from a fractional shortening of one maximizing array

The shortened size and the population loss factor may depend on n.
If their product after raising the size to a fixed power consumes
at most half of the corresponding power of n, the remaining half
can pay any polynomial error of at most that degree.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedFraction

open Challenge Filter

set_option autoImplicit false
noncomputable section

variable {n m D B a k : ℕ}

def Reduction (n k B a : ℕ) : Prop :=
  ∃ m D : ℕ, 0 < m ∧ m < n ∧ 2*D*m^k ≤ n^k ∧
    maxCount n ≤ D*maxCount m + B*n^a

theorem isolated (ak : a ≤ k) (h : ∀ᶠ n : ℕ in atTop, Reduction n k B a) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^k) := by
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  let C := max (2*B) (maxCount N)
  refine ⟨C,(bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr ?_)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ N
    · have le : maxCount N ≤ C := le_max_right ..
      exact ((maxCount_mono hn small).trans le).trans
        (Nat.le_mul_of_pos_right C (pow_pos hn k))
    obtain ⟨m,D,hm,down,shrink,pay⟩ := large n (by omega)
    have first : 2*(D*maxCount m) ≤ C*n^k := calc
      _ ≤ 2*(D*(C*m^k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ih m down hm))
      _ = C*(2*D*m^k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ shrink
    have second : 2*(B*n^a) ≤ C*n^k := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_right hn ak)
    omega

theorem cube (small : 4*m ≤ 3*n) : 2*m^3 ≤ n^3 := by
  have h := Nat.pow_le_pow_left small 3
  rw [mul_pow,mul_pow] at h
  norm_num at h
  omega

def degree (D a : ℕ) := max a (3*(Nat.log 2 D+2))

theorem fits (D a : ℕ) (small : 4*m ≤ 3*n) :
    2*D*m^(degree D a) ≤ n^(degree D a) := by
  let e := Nat.log 2 D + 2
  have large : 2*D ≤ 2^e := by
    have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
    rw [show e = Nat.log 2 D + 1 + 1 from rfl,pow_succ,mul_comm]
    exact Nat.mul_le_mul_right _ lt.le
  have base : 2*D*m^(3*e) ≤ n^(3*e) := by
    apply (Nat.mul_le_mul_right _ large).trans
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (cube small) _
  have extend : 3*e ≤ degree D a := le_max_right ..
  have both := Nat.mul_le_mul base (Nat.pow_le_pow_left (show m ≤ n by omega)
    (degree D a - 3*e))
  rwa [mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le extend] at both

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedFraction
