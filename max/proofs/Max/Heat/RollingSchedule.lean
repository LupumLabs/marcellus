import Max.Heat.HarmonicLiftRollingFits

/-! Exact replay of a proposed sequence of rolling block widths. -/

namespace Max.HarmonicLiftRolling

set_option autoImplicit false

/-- The rejection branch must have enough overhead for the entire
outer height. Only yes needs the remainder of the certificate. -/
def accepts (m h k : ℕ) : List ℕ → Bool
  | [] => decide (h = 0 ∧ (m = 0 ∨ m+2 ≤ k))
  | c :: cs =>
    let r := k-c-1
    let e := r-h
    decide (0 < c ∧ c ≤ h ∧ c < k ∧ m < r ∧ 2*m ≤ e*(e-1)) && accepts h (h-c) r cs

theorem fits_of_accepts {m h k : ℕ} {cs : List ℕ} (le : h ≤ m) (ok : accepts m h k cs = true) :
    Fits m h k := by
  induction cs generalizing m h k with
  | nil =>
    simp only [accepts, decide_eq_true_eq] at ok
    rcases ok with ⟨rfl, rfl | cost⟩
    · exact .stop
    exact .last cost
  | cons c cs ih =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨pos, size, _, room, tri⟩, next⟩ := ok
    exact .step pos size tri (by omega) (by omega) (ih (Nat.sub_le _ _) next)

theorem Fits.accepted {m h k : ℕ} (plan : Fits m h k) :
    ∃ cs, accepts m h k cs = true := by
  induction plan with
  | stop => exact ⟨[], by simp [accepts]⟩
  | last cost => exact ⟨[], by simp [accepts, cost]⟩
  | @step m h k c e pos size room outer inner _ ih =>
    obtain ⟨cs, ok⟩ := ih
    refine ⟨c :: cs, ?_⟩
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨pos, size, by omega, by omega,
      Nat.le_trans room (Nat.mul_le_mul (by omega) (by omega))⟩, ok⟩

end Max.HarmonicLiftRolling
