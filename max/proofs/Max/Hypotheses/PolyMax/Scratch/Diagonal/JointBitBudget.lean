import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBitLoss
import Max.Hypotheses.PolyMax.SignSpread.Rate

/-! # Exponential bit depth within an exponential test at a smaller rate

The uniform fee at d bits is polynomial in d. In particular, samples
of size 2^(n/k) eventually absorb the fee for 2^floor(n/(8k)) bits.
At the smaller depth used by the joint table, we reserve a separate
polynomial factor with the same exponential loss as the earlier tests.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBitBudget

open SignSpread JointDepth Filter

set_option autoImplicit false
noncomputable section

variable {k L n : ℕ}

def depth (n k : ℕ) := 2^(n/(8*k))

def cut (L : ℕ) := 2^(L/2)

theorem bit (n u : ℕ) : budget n (2^u) ≤ 2^174*n^30*2^(6*u) := by
  have s : 2^u+1 ≤ 2*2^u := by have := Nat.one_le_two_pow (n := u); omega
  unfold budget
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s 6)).trans_eq ?_
  rw [mul_comm 6 u,pow_mul]
  ring

theorem half (n L : ℕ) :
    budget n (cut L) ≤ 2^174*n^30*2^(3*L) :=
  (bit n (L/2)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem room (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, 2*n + 4*budget n (depth n k) < 2^(n/k) := by
  have pos : 0 < 8*k := by omega
  filter_upwards [Rate.poly (2^174) (8*k) 30 pos,Rate.poly 1 (8*k) 1 pos,
    eventually_ge_atTop (3*(8*k))] with n small thin high
  let u := n/(8*k)
  have level : 3 ≤ u := (Nat.le_div_iff_mul_le pos).mpr high
  have large : 8*u ≤ n/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [mul_assoc,mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have a : budget n (depth n k) ≤ 2^(7*u) :=
    (bit n u).trans ((Nat.mul_le_mul_right _ small).trans_eq (by
      change 2^u * 2^(6*u) = _
      rw [← pow_add,show u+6*u=7*u by omega]))
  have b : n ≤ 2^(7*u) := (show n ≤ 2^u by simpa [u] using thin).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have c : 8 * 2^(7*u) ≤ 2^(n/k) := by
    rw [show 8 = (2:ℕ)^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have : 0 < 2^(7*u) := by positivity
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBitBudget
