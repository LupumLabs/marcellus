import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchGate

/-! # Uniform subexponential growth from geometric shortening

Bound the inventory at every smaller size before the inductive
step. This works when the actual shortening ratio varies, and
the loss at each step can be any subexponential function.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchGrowth

open Electrostatics Challenge JointWeakDeleteGeneric JointMixedStar
open JointBatchLimit JointBatchPay JointBatchOdds JointBatchClass Filter
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m M k R a J K H D B : ℕ}

variable {d t C L : ℕ}

theorem scale (hd : 0 < d) (small : 4*t ≤ 3*n) :
    t/d + 3*(n/(16*d)) ≤ n/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  have ht := Nat.div_mul_le_self t d
  have hn := Nat.div_mul_le_self n (16*d)
  rw [mul_left_comm] at hn
  rw [add_mul,mul_assoc]
  omega

theorem absorb {b S X Y E : ℕ} (hb : 0 < b) (hs : 0 < S)
    (price : L ≤ 2^b) (fee : E ≤ 2^b) (orig : X ≤ L*(Y+E))
    (smaller : Y ≤ S*2^t) : X ≤ S*2^(t+3*b) := by
  have a := Nat.mul_le_mul_left S (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show t ≤ t+b by omega))
  have c := (fee.trans (Nat.pow_le_pow_right (by decide) (show b ≤ t+b by omega))).trans
    (Nat.le_mul_of_pos_left _ hs)
  refine orig.trans ((Nat.mul_le_mul price (Nat.add_le_add (smaller.trans a) c)).trans ?_)
  rw [← two_mul,show 2^b*(2*(S*2^(t+b))) = S * 2^(t+b+1+b) by
    rw [pow_add _ (t+b+1) b,pow_succ]; ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem bound (hd : 0 < d) (h : ∀ᶠ n : ℕ in atTop,
    ∃ L ≤ 2^(n/(16*d)), JointBatchGate.Step n L C) :
    ∃ S : ℕ, ∀ n : ℕ, 0 < n → maxCount n ≤ S*2^(n/d) := by
  obtain ⟨N,large⟩ := eventually_atTop.mp
    (h.and ((SignSpread.Rate.poly C (16*d) 55 (by omega)).and
      (eventually_ge_atTop (16*d))))
  refine ⟨maxCount N+1,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases tiny : n ≤ N
    · exact (maxCount_mono hn tiny).trans ((Nat.le_succ _).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
    obtain ⟨⟨L,low,t,ht,small,le⟩,fee,room⟩ := large n (by omega)
    have hb : 0 < n/(16*d) := Nat.div_pos room (by omega)
    exact (absorb hb (Nat.succ_pos _) low fee le (ih t (by omega) ht)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (scale hd small)))

theorem subexp (h : ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop,
    ∃ L ≤ 2^(n/d), JointBatchGate.Step n L C) : SignSpread.Rate.Subexp := by
  intro d hd
  obtain ⟨S,ok⟩ := bound (show 0 < 2*d by omega) (h _ (by omega))
  filter_upwards [SignSpread.Rate.poly S (2*d) 0 (by omega),
    eventually_gt_atTop 0] with n le pos
  rw [pow_zero,mul_one] at le
  apply (ok n pos).trans
  apply (Nat.mul_le_mul_right _ le).trans
  rw [← pow_add,← two_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [mul_assoc,mul_left_comm]
  exact Nat.div_mul_le_self _ _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchGrowth
