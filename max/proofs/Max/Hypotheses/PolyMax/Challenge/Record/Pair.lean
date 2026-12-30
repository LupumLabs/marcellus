import Max.Hypotheses.PolyMax.Discrete.Dilation
import Max.Hypotheses.PolyMax.Challenge.Statement

/-! # A dominant pair of opposite charges

The same two indices will work at every selected equilibrium. The
aperture, weight imbalance, relative contribution of all other sites
and relative Jacobian norm can be made arbitrarily small.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {i j : Fin n} {δ : ℝ}

def mass (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :=
  |q i| / ‖x - p i‖^3

def axis (p : Fin n → Space) (x : Space) (i : Fin n) :=
  ‖x - p i‖⁻¹ • (x - p i)

/-- R2.H2.R3.H3 with a specified maximal label. -/
def NarrowAt (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (a : Fin n) : Prop :=
  (∀ k, mass p q x k ≤ mass p q x a) ∧
    (∀ k, ((1/1024 : ℝ)/n)*mass p q x a ≤ mass p q x k →
      (15/16 : ℝ)*‖x-p k‖ ≤ |⟪axis p x a,x-p k⟫|) ∧
    ∃ k, ((1/1024 : ℝ)/n)*mass p q x a ≤ mass p q x k ∧ q a * q k < 0

/-- The maximal site may depend on x. -/
def Narrow (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Prop :=
  ∃ a, NarrowAt p q x a

structure Link (δ : ℝ) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space)
    (i j : Fin n) : Prop where
  close : (1-δ)*mass p q x i < mass p q x j
  aligned : (1-δ)*‖x-p j‖ < |⟪axis p x i,x-p j⟫|
  small : ∀ k, k ≠ i → k ≠ j → (n : ℝ) * mass p q x k < δ * mass p q x i
  weak : ‖jacobian p q x‖ < δ * mass p q x i

structure Pair (δ : ℝ) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space)
    (i j : Fin n) : Prop where
  opposite : q i * q j < 0
  left : Link δ p q x i j
  right : Link δ p q x j i

theorem axis_self (off : x ≠ p i) : ⟪axis p x i,x-p i⟫ = ‖x-p i‖ := by
  have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr off)
  rw [axis,real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp

theorem Link.narrow_at (h : Link δ p q x i j) (off : ∀ a, x ≠ p a)
    (tiny : δ ≤ 1/1024) (opp : q i * q j < 0) (le : mass p q x j ≤ mass p q x i) :
    NarrowAt p q x i := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hm : 0 ≤ mass p q x i := by unfold mass; positivity
  have lo : (1/1024 : ℝ)/n ≤ 1-δ :=
    (div_le_self (by norm_num) hn).trans (by linarith)
  have hi (k) (a : k ≠ i) (b : k ≠ j) : mass p q x k < 1/1024/n * mass p q x i := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by linarith : (0:ℝ) < n),mul_comm]
    exact (h.small k a b).trans_le (mul_le_mul_of_nonneg_right tiny hm)
  refine ⟨?_,?_,j,(mul_le_mul_of_nonneg_right lo hm).trans h.close.le,opp⟩
  · intro k
    rcases eq_or_ne k i with rfl|a
    · exact le_rfl
    rcases eq_or_ne k j with rfl|b
    · exact le
    exact (hi k a b).le.trans (mul_le_of_le_one_left hm
      ((div_le_self (by norm_num) hn).trans (by norm_num)))
  · intro k large
    rcases eq_or_ne k i with rfl|a
    · rw [axis_self (off _), abs_of_nonneg (norm_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    rcases eq_or_ne k j with rfl|b
    · exact (mul_le_mul_of_nonneg_right (by linarith : 15/16 ≤ 1-δ)
        (norm_nonneg _)).trans h.aligned.le
    exact (large.not_gt (hi k a b)).elim

theorem Link.narrow (h : Link δ p q x i j) (off : ∀ a, x ≠ p a)
    (tiny : δ ≤ 1/1024) (opp : q i * q j < 0) (le : mass p q x j ≤ mass p q x i) :
    Narrow p q x :=
  ⟨i,h.narrow_at off tiny opp le⟩

theorem Pair.narrow (h : Pair δ p q x i j) (off : ∀ a, x ≠ p a) (tiny : δ ≤ 1/1024) :
    Narrow p q x := by
  rcases le_total (mass p q x j) (mass p q x i) with a|b
  · exact h.left.narrow off tiny h.opposite a
  · exact h.right.narrow off tiny (by rw [mul_comm]; exact h.opposite) b

/-- Spatial and charge dilations multiply all inverse-cube masses by one factor. -/
theorem mass_smul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :
    mass (a • p) (b • q) (a • x) i = b / a^3 * mass p q x i := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,← smul_sub,norm_smul,Real.norm_of_nonneg ha.le,
    abs_mul,abs_of_pos hb,mul_pow]
  ring

theorem Link.smul (h : Link δ p q x i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Link δ (a • p) (b • q) (a • x) i j := by
  have pos : 0 < b / a^3 := by positivity
  have dir : axis (a • p) (a • x) i = axis p x i := by
    rw [axis,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_of_nonneg ha.le,smul_smul,
      mul_inv_rev, mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]
    rfl
  constructor
  · rw [mass_smul ha hb,mass_smul ha hb,mul_left_comm]
    exact mul_lt_mul_of_pos_left h.close pos
  · rw [dir,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_of_nonneg ha.le,
      real_inner_smul_right,abs_mul,abs_of_pos ha,mul_left_comm]
    exact mul_lt_mul_of_pos_left h.aligned ha
  · intro k ne nk
    rw [mass_smul ha hb,mass_smul ha hb,mul_left_comm,mul_left_comm δ]
    exact mul_lt_mul_of_pos_left (h.small k ne nk) pos
  · rw [jacobian_dilate p q x ha b,norm_smul,Real.norm_of_nonneg pos.le,
      mass_smul ha hb,mul_left_comm δ]
    exact mul_lt_mul_of_pos_left h.weak pos

theorem Pair.smul (h : Pair δ p q x i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Pair δ (a • p) (b • q) (a • x) i j := by
  refine ⟨?_,h.left.smul ha hb,h.right.smul ha hb⟩
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_pos hb hb) h.opposite

end
end Max.Hypotheses.PolyMax.Challenge.Record
