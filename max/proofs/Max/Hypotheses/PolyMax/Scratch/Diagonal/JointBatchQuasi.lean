import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchGate

/-! # Quasipolynomial growth for polynomially rare rows

A bound polynomial in n on the multiplier in the geometric
step gives an explicit degree growing logarithmically with n.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchQuasi

open Electrostatics Challenge JointWeakDeleteGeneric JointMixedStar
open JointBatchGate JointBatchOdds Filter
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m M k R a J K H D B A P U C L d : ℕ}

open JointMixedFraction

def power (U P n : ℕ) := JointMixedFraction.degree (U*n^P) (P+55)

theorem mono (U P : ℕ) (h : m ≤ n) : power U P m ≤ power U P n := by
  apply max_le_max le_rfl
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.log_mono_right (Nat.mul_le_mul_left U (Nat.pow_le_pow_left h P))) _)

theorem logarithmic (U P n : ℕ) :
    power U P n ≤ P+55+3*(Nat.log 2 U+P*(Nat.log 2 n+1)+3) := by
  have le : U*n^P ≤ 2^(Nat.log 2 U+1+P*(Nat.log 2 n+1)) := by
    rw [pow_add _ (Nat.log 2 U+1),mul_comm P,pow_mul]
    exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le P)
  have h := Nat.log_mono_right (b := 2) le
  rw [Nat.log_pow (by decide : 1 < 2)] at h
  unfold power JointMixedFraction.degree
  omega

theorem growth (h : ∀ᶠ n : ℕ in atTop,
    ∃ L ≤ U*n^P, JointBatchGate.Step n L C) :
    ∃ c : ℕ, IsolatedBound (fun n => c*n^(power U P n)) := by
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  let c := max (2*(U*C)) (maxCount N)
  refine ⟨c,(bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr ?_)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ N
    · exact ((maxCount_mono hn small).trans (show maxCount N ≤ c from le_max_right ..)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hn _))
    obtain ⟨L,low,t,ht,down,le⟩ := large n (by omega)
    have less : t < n := by omega
    have ind := (ih t less ht).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_right ht (mono U P less.le)))
    have start := le.trans (Nat.mul_le_mul_right _ low)
    rw [mul_add,show U*n^P*(C*n^55) = U*C*n^(P+55) by rw [pow_add]; ring] at start
    have first : 2*(U*n^P*maxCount t) ≤ c*n^(power U P n) := calc
      _ ≤ 2*(U*n^P*(c*t^(power U P n))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ind)
      _ = c*(2*(U*n^P)*t^(power U P n)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (fits (U*n^P) (P+55) down)
    have second : 2*(U*C*n^(P+55)) ≤ c*n^(power U P n) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_right hn (le_max_left ..))
    omega

def Target (M k R a J K B A U P : ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∃ H D : ℕ, H ≤ A*(Nat.log 2 n+1) ∧ 0 < D ∧ D ≤ U*n^P ∧
    Witness n M k R a J K H D B

theorem multiplier (hn : 0 < n) (low : H ≤ A*(Nat.log 2 n+1)) :
    2^H ≤ 2^A*n^A := by
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) low).trans
  rw [mul_comm,pow_mul,pow_succ,mul_pow,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hn.ne') _)

theorem quasi (h : Target M k R a J K B A U P) :
    ∃ c : ℕ, IsolatedBound (fun n => c*n^(power (32*U*2^A) (P+A) n)) := by
  obtain ⟨C,pay⟩ := JointBatchGate.step B
  apply growth (C := C)
  filter_upwards [h,SignSpread.Rate.poly (2^A) 18 A (by decide),eventually_ge_atTop 200000000]
    with n ok poly large
  obtain ⟨H,D,low,hd,price,wit⟩ := ok
  have le := multiplier (by omega) low
  have frac := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (le.trans poly)
  refine ⟨2*D*factor H,?_,pay large (by omega) hd wit⟩
  unfold factor
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 price) (Nat.mul_le_mul_left 16 le)).trans_eq
  rw [pow_add]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchQuasi
