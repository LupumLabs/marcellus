import Max.Hypotheses.PolyMax.SignSpread.DeleteRate

/-! # Simultaneous growth against every smaller size

Test strict upper records of the normalized sequence M(n)^d / 2^n
above one. If the signed maximum is not subexponential these records
occur at arbitrarily large sizes for one fixed d. Every smaller size
then pays a strict exponential penalty in the number of labels saved,
even when that smaller size is chosen after inspecting the record.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneRecord

open Challenge SignSpread Filter

set_option autoImplicit false

variable {n m d r : ℕ}

structure Record (n d : ℕ) : Prop where
  large : 2^n < maxCount n ^ d
  all : ∀ m < n, 2^(n-m) * maxCount m ^ d < maxCount n ^ d

theorem cap (a : Record n d) (hm : m < n) (save : r ≤ n-m) :
    2^(r/d) * maxCount m < maxCount n := by
  by_contra! le
  have h := Nat.pow_le_pow_left le d
  rw [mul_pow,← pow_mul] at h
  exact (a.all m hm).not_ge (h.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) ((Nat.div_mul_le_self r d).trans save))))

theorem high (a : Record n d) : 2^(n/d) < maxCount n := by
  by_contra! le
  have h := Nat.pow_le_pow_left le d
  rw [← pow_mul] at h
  exact a.large.not_ge (h.trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n d)))

theorem bounded (h : ∀ᶠ n in atTop, ¬ Record n d) :
    ∃ C : ℕ, ∀ n, maxCount n ^ d ≤ C * 2^n := by
  obtain ⟨N,away⟩ := eventually_atTop.mp h
  let C := 1 + (Finset.range N).sup (fun i => maxCount i ^ d)
  have cp : 1 ≤ C := Nat.le_add_right _ _
  refine ⟨C,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < N
    · exact le_trans (Finset.le_sup (f := fun i => maxCount i ^ d) (Finset.mem_range.mpr small))
        ((Nat.le_add_left _ 1).trans (Nat.le_mul_of_pos_right C (by positivity)))
    by_cases plenty : 2^n < maxCount n ^ d
    · have fail : ¬ ∀ m < n, 2^(n-m) * maxCount m ^ d < maxCount n ^ d :=
        fun ok => away n (le_of_not_gt small) ⟨plenty,ok⟩
      push Not at fail
      obtain ⟨m,hm,step⟩ := fail
      calc
        _ ≤ 2^(n-m) * (C * 2^m) := step.trans (Nat.mul_le_mul_left _ (ih m hm))
        _ = _ := by rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hm.le]
    exact (le_of_not_gt plenty).trans (Nat.le_mul_of_pos_left _ cp)

theorem absorb (hd : 0 < d) (C : ℕ) (hn : C+2*d ≤ n)
    (le : maxCount n ^ (2*d) ≤ C * 2^n) : maxCount n ≤ 2^(n/d) := by
  have rem := Nat.mod_lt n hd
  have eq := Nat.div_add_mod n d
  have room : C+n ≤ n/d*(2*d) := by
    rw [mul_left_comm,Nat.mul_comm (n/d)]
    omega
  have ub : maxCount n ^ (2*d) ≤ (2^(n/d))^(2*d) := by
    refine le.trans ((Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := C)).le).trans ?_)
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) room
  exact le_of_not_gt (fun bad => ub.not_gt (Nat.pow_lt_pow_left bad (by omega)))

theorem criterion : (∀ d : ℕ, 0 < d → ∀ᶠ n in atTop, ¬ Record n d) ↔ Rate.Subexp := by
  constructor
  · intro h d hd
    obtain ⟨C,cap⟩ := bounded (h (2*d) (by omega))
    exact (eventually_ge_atTop (C+2*d)).mono fun n hn => absorb hd C hn (cap n)
  intro h d hd
  exact (h d hd).mono fun _ le recd => (high recd).not_ge le

theorem frequent (h : ¬ Rate.Subexp) :
    ∃ d : ℕ, 0 < d ∧ ∃ᶠ n in atTop, Record n d := by
  have no := mt criterion.mp h
  push Not at no
  exact no

end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneRecord
