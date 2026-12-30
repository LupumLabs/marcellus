import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetFailure

/-! # Bit cost of a shared chart selected at the centre

For a conditioning allowance 2^b and order cutoff d, the spatial
clearance loss is at most 21+⌈log₂ n⌉+2b+(4+b)(2d−1) bits. Failure
at this budget forces an expensive real test or a simultaneous drop
of (d+1)(⌊log₂ n⌋+b)+3d bits in the first n axial coefficients.
The normalized complex source moments lose one bit less.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetBits

open Electrostatics BranchJetFailure BranchJetCover

set_option autoImplicit false
noncomputable section

def spatial (n d b : ℕ) := 21 + Nat.clog 2 n + 2*b + (4+b)*(2*d-1)
def drop (n d b : ℕ) := Nat.log 2 n + b + (3 + Nat.log 2 n + b)*d

theorem room (n d b : ℕ) : loss n d (2^b) ≤ 2^(spatial n d b) := by
  have hn : (n:ℝ) ≤ 2^Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  calc
    _ = (1179648:ℝ) * n * 2^(2*b) * (16*2^b)^(2*d-1) := by
      rw [loss,Nat.mul_comm 2 b,pow_mul]
      ring
    _ ≤ (2:ℝ)^21 * 2^Nat.clog 2 n * 2^(2*b) * (2^4*2^b)^(2*d-1) := by
      gcongr <;> norm_num
    _ = _ := by simp only [spatial,pow_add,pow_mul]

theorem depth (n : ℕ) [NeZero n] (d b : ℕ) :
    12*(2:ℝ)^drop n d b ≤ (12*n*2^b)^(d+1) := by
  have hn : (2:ℝ)^Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne n)
  rw [drop,pow_add,pow_mul,pow_add,pow_add,pow_add,pow_succ']
  calc
    _ ≤ 12 * (n * (2:ℝ)^b * (12*n*2^b)^d) := by gcongr; norm_num
    _ = _ := by ring

theorem obstruction {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}
    (inj : Function.Injective p) (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (d b : ℕ) (miss : ¬HeightAdaptiveJetShort.Measured p q (drop n d b) (spatial n d b) c) :
    Cancelled p q c (2^b) (drop n d b) ∨ Refused p q c (2^b) d :=
  failure inj live root (one_le_pow₀ (by norm_num)) (room ..) (depth ..) miss

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetBits
