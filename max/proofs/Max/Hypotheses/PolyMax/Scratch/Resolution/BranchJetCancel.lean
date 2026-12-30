import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSignal

/-! # A high winning order forces simultaneous cancellation

At T = gap/(768nD), an outer winner m > d bounds every one of the
first n axial coefficients by 12·(12nD)^(−d−1) times gap·slope. Every
normalized complex null direction then gives the same bound with 24
for all n signed source power sums. The scale and the sources are fixed
before choosing any order or direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCancel

open Electrostatics Conditioned BranchJetSignal BranchJetMeasure BranchJetPick
open HeightAdaptiveDecay HeightAdaptivePower
open SplitScale (gap gap_pos)

set_option autoImplicit false
noncomputable section

variable {n d m K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {D : ℝ}

theorem index (root : Equilibrium p q c) (w : Wins p q c D m) : 0 < m := by
  by_contra! z
  have a := w.pos
  simp [Nat.eq_zero_of_le_zero z,BranchJetMeasure.start root.2] at a

theorem outer_bound (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (dp : 0 < D) (hk : 0 < m) :
    (12*n*D)^m * amp p q c (outer p c D) m ≤ 12*(gap p c*slope p q c) := by
  have gp := gap_pos off
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have le := bound off q hk
  rw [identity p q c gp] at le
  rw [identity p q c (positive off dp),← mul_assoc,← mul_pow]
  have eq : 12*n*D*outer p c D = gap p c / 64 := by
    unfold outer
    field_simp
    norm_num
  rw [eq,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (64:ℝ)^m)]
  exact le.trans_eq (by ring)

theorem packet (off : ∀ i, c ≠ p i) (dp : 1 ≤ D) (w : Wins p q c D m)
    (late : d < m) :
    Initial p q c (outer p c D) (12*(gap p c*slope p q c)/(12*n*D)^(d+1)) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have dd := zero_lt_one.trans_le dp
  have base : 1 ≤ 12*n*D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hn) dp
  have tp := positive off dd
  apply initial off
  intro j hj
  rw [identity p q c tp]
  apply (w.upper j hj).trans
  rw [← identity p q c tp]
  have l := outer_bound off q dd (Nat.zero_lt_of_lt late)
  rw [le_div_iff₀' (pow_pos (zero_lt_one.trans_le base) _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base late) (nonneg ..)).trans l

theorem powers (off : ∀ i, c ≠ p i) (dp : 1 ≤ D) (w : Wins p q c D m)
    (late : d < m) (z : NullDirection) (one : ‖z.u‖ = 1) (j : ℕ) (hj : j < n) :
    ‖power p q c (outer p c D) z j‖ ≤
      24*(gap p c*slope p q c)/(12*n*D)^(d+1) := by
  exact (HeightAdaptiveDecay.start off (packet off dp w late) one j hj).trans_eq (by ring)

theorem small (off : ∀ i, c ≠ p i) (dp : 1 ≤ D) (w : Wins p q c D m)
    (late : d < m) (budget : 12*2^K ≤ (12*n*D)^(d+1)) :
    Initial p q c (outer p c D) (gap p c*slope p q c/2^K) := by
  intro j hj u one
  apply (packet off dp w late j hj u one).trans
  have t : 0 < (2:ℝ)^K := by positivity
  apply le_trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (baseline off q))
    (show 0 < (12:ℝ)*2^K by positivity) budget)
  field_simp
  exact le_rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCancel
