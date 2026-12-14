import Max.Hypotheses.Electrostatics.KernelEnergy
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # From ordered derivatives to moments of the shifted Laplacian

Expand one pair of generators at a time. The rotations need not commute.
Orthogonality controls the absolute sum of the unweighted layer pairings.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Finset Real

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] {g : ι → E} {h : E}

private theorem pythagoras (orth : ∀ i j, i ≠ j → inner ℝ (g i) (g j) = 0) :
    ‖∑ i, g i‖^2 = ∑ i, ‖g i‖^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, ← real_inner_self_eq_norm_sq]
  exact sum_eq_single_of_mem i (mem_univ i) fun j _ ne => orth i j ne.symm

theorem pairing_energy (orth : ∀ i j, i ≠ j → inner ℝ (g i) (g j) = 0)
    (hh : ‖h‖ ≤ 4) (hg : ‖∑ i, g i‖ ≤ 1) :
    ∑ i, |inner ℝ h (g i)| ≤ 4 := by
  let a i := if 0 ≤ inner ℝ h (g i) then g i else -g i
  have ha : ∀ i j, i ≠ j → inner ℝ (a i) (a j) = 0 := by
    intro i j hij
    unfold a
    split_ifs <;> simp [orth i j hij]
  have na : ‖∑ i, a i‖ ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [pythagoras ha]
    have h' := pow_le_pow_left₀ (norm_nonneg _) hg 2
    rw [pythagoras orth] at h'
    simpa only [show ∀ i, ‖a i‖ = ‖g i‖ by intro i; unfold a; split <;> simp] using h'
  have eq (i : ι) : |inner ℝ h (g i)| = inner ℝ h (a i) := by
    unfold a
    split
    · exact abs_of_nonneg ‹_›
    · rw [inner_neg_right, abs_of_neg (lt_of_not_ge ‹_›)]
  simp only [eq, ← inner_sum]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hh na (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)))

def word (X : Fin 4 → Module.End ℝ E) : List (Fin 4) → E → E
  | [], u => u
  | i :: l, u => word X l (X i u)

/-- The scalar generator contributes positively, the three rotations negatively. -/
def sign (i : Fin 4) : ℝ := if i = 0 then 1 else -1

variable {X : Fin 4 → Module.End ℝ E} {l : ι → ℝ}

theorem word_moment_bound (eigen : ∀ i u, ∑ j, sign j * inner ℝ (X j (X j u)) (g i) =
    l i ^ 2 * inner ℝ u (g i)) {k : ℕ} {C : ℝ}
    (bound : ∀ w : List (Fin 4), w.length = 2*k → |inner ℝ (word X w h) (∑ i, g i)| ≤ C) :
    |∑ i, inner ℝ h (g i) * l i ^ (2*k)| ≤ 4^k * C := by
  induction k generalizing h with
  | zero => simpa [word, inner_sum] using bound [] rfl
  | succ k ih =>
    have eq (i : ι) :
        inner ℝ h (g i) * l i ^ (2*(k+1)) =
        ∑ j, sign j * (inner ℝ (X j (X j h)) (g i) * l i ^ (2*k)) := by
      simp only [← mul_assoc, ← sum_mul, eigen, Nat.mul_succ, pow_add]
      ring
    simp only [eq]
    rw [sum_comm]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _ : Fin 4, 4^k * C)
    · refine sum_le_sum fun j _ => ?_
      rw [← mul_sum, abs_mul, show |sign j| = 1 by unfold sign; split <;> norm_num, one_mul]
      exact ih fun w hw => bound (j :: j :: w) (by simp [hw, Nat.mul_succ])
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, pow_succ]
      exact le_of_eq (by ring)

theorem power_bound (eigen : ∀ i u, ∑ j, sign j * inner ℝ (X j (X j u)) (g i) =
    l i ^ 2 * inner ℝ u (g i)) {k : ℕ} {t L : ℝ} (ht : 0 < t)
    (bound : ∀ w : List (Fin 4), w.length = 2*k →
      |inner ℝ (word X w h) (∑ i, g i)| ≤
        4 * (100 * (↑(2*k : ℕ) : ℝ) / t) ^ (2*k) * exp (-(t*L)/8)) :
    |∑ i, inner ℝ h (g i) * (t*l i) ^ (2*k)| ≤
      4 * (4 ^ k * (100 * (↑(2*k : ℕ) : ℝ)) ^ (2*k) * exp (-(t*L)/8)) := by
  have eq (i : ι) : inner ℝ h (g i) * (t*l i)^(2*k) =
      t^(2*k) * (inner ℝ h (g i) * l i^(2*k)) := by rw [mul_pow, mul_left_comm]
  simp only [eq, ← mul_sum, abs_mul, abs_of_pos (pow_pos ht _)]
  apply (mul_le_mul_of_nonneg_left (word_moment_bound eigen bound) (pow_pos ht _).le).trans_eq
  rw [div_pow]
  field_simp


/-- Absolute mass and low-order moments used by the reflection argument. -/
def PairingBounds (c l : ι → ℝ) (t L : ℝ) : Prop :=
  (∑ i, |c i| ≤ 4) ∧ ∀ k : ℕ, 0 < k → 256 * (k : ℝ) ≤ t*L →
    |∑ i, c i * (t*l i) ^ (2*k)| ≤
      4 * (4 ^ k * (100 * (↑(2*k : ℕ) : ℝ)) ^ (2*k) * exp (-(t*L)/8))

/-- The vectors g are the orthogonal layers of FQ. Move the signed
sum of squares across the pairing before bounding each ordered word. -/
theorem PairingBounds.of_rotations {m L : ℕ} {t α : ℝ} {μ ν : ℕ → E}
    {B : E →ₗ[ℝ] E} (layers : KernelLayers m (exp (-t)) α μ ν B)
    (ht : 0 < t) (hL : L ≤ 2*m/3) (h0 : ‖μ 0‖ ≤ 1)
    (ho : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L, i ≠ j → inner ℝ (μ i) (μ j) = 0)
    (orth : ∀ i j, i ≠ j → inner ℝ (g i) (g j) = 0) (hg : ‖∑ i, g i‖ ≤ 1)
    (eigen : ∀ i u, ∑ j, sign j * inner ℝ (X j (X j u)) (g i) =
      l i ^ 2 * inner ℝ u (g i))
    (words : ∀ k : ℕ, 0 < k → 256 * (k : ℝ) ≤ t*L →
      ∀ w : List (Fin 4), w.length = 2*k →
      |inner ℝ (word X w (∑ i ∈ Icc 0 L, μ i)) (∑ i, g i)| ≤
        4 * (100 * (↑(2*k : ℕ) : ℝ) / t) ^ (2*k) * exp (-(t*L)/8)) :
    PairingBounds (fun i => inner ℝ (∑ j ∈ Icc 0 L, μ j) (g i)) l t L := by
  have hr := exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have small := low_norm layers hr hL h0 ho
  exact ⟨pairing_energy orth (small.trans (Real.sqrt_le_iff.mpr (by norm_num))) hg,
    fun k hk h => power_bound eigen ht (words k hk h)⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
