import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Signed moments for finite polynomial tests

A finite signed sum reproducing monomials at one gives a lower bound
on every normalized polynomial's maximum sampled absolute value.
Matching primal samples and dual mass certify the optimum.
-/

namespace Mhd.Certificates.Polynomial.SignedMoments
noncomputable section

variable {ι : Type*} [Fintype ι] {d : ℕ} {x w : ι → ℝ} {η : ℝ}

abbrev Coeff (d : ℕ) := Fin (d + 1) → ℝ

def value (a : Coeff d) (t : ℝ) : ℝ :=
  ∑ k, a k * t ^ k.val

def Moments (d : ℕ) (x w : ι → ℝ) : Prop :=
  ∀ k : Fin (d + 1), ∑ j, w j * (x j) ^ k.val = 1

def mass (w : ι → ℝ) : ℝ := ∑ j, |w j|

def Primal (x : ι → ℝ) (a : Coeff d) (η : ℝ) : Prop :=
  value a 1 = 1 ∧ ∀ j, |value a (x j)| ≤ η

theorem Moments.weaken (hw : Moments d x w) {e : ℕ} (he : e ≤ d) :
    Moments e x w := by
  intro k
  exact hw ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ he)⟩

theorem Moments.reproduce (hw : Moments d x w) (a : Coeff d) :
    ∑ j, w j * value a (x j) = value a 1 := by
  simp only [value, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_left_comm (w _) (a k), ← Finset.mul_sum, hw k, one_pow]

theorem Moments.total (hw : Moments d x w) : ∑ j, w j = 1 := by
  simpa using hw 0

/-- This form also applies when local matrix identities give the
reproduced value directly, without recovering individual coefficients. -/
theorem sample_bound {y : ι → ℝ} (hy : ∑ j, w j * y j = 1)
    (hb : ∀ j, |y j| ≤ η) : 1 ≤ mass w * η := by
  calc
    (1 : ℝ) = |∑ j, w j * y j| := by rw [hy, abs_one]
    _ ≤ ∑ j, |w j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ mass w * η := by
      rw [mass, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)

theorem Moments.bound (hw : Moments d x w) {a : Coeff d} (ha : Primal x a η) :
    1 ≤ mass w * η :=
  sample_bound ((hw.reproduce a).trans ha.1) ha.2

/-- Strict sampled inequalities exclude the equality case as well. -/
theorem Moments.strict_bound (hw : Moments d x w) {a : Coeff d}
    (ha : value a 1 = 1) (hb : ∀ j, |value a (x j)| < η) : 1 < mass w * η := by
  have hn : ∃ j, w j ≠ 0 := by
    by_contra! h
    have ht := hw.total
    simp [h] at ht
  obtain ⟨j,hj⟩ := hn
  calc
    (1 : ℝ) = |∑ i, w i * value a (x i)| := by rw [hw.reproduce,ha,abs_one]
    _ ≤ ∑ i, |w i * value a (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ < mass w * η := by
      rw [mass, Finset.sum_mul]
      apply Finset.sum_lt_sum
      · intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb i).le (abs_nonneg _)
      · refine ⟨j, Finset.mem_univ _, ?_⟩
        rw [abs_mul]
        exact mul_lt_mul_of_pos_left (hb j) (abs_pos.mpr hj)

/-- A matching pair certifies both attainment and optimality, with no
distinctness condition or assumption about linear programming duality. -/
theorem Moments.optimum (hw : Moments d x w) {a : Coeff d} (ha : Primal x a η)
    (hmatch : mass w * η = 1) :
    ∀ ε : ℝ, (∃ b : Coeff d, Primal x b ε) ↔ η ≤ ε := by
  have hm : 0 < mass w := by
    have hnn : 0 ≤ mass w := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact lt_of_le_of_ne hnn fun h => by rw [← h,zero_mul] at hmatch; exact zero_ne_one hmatch
  intro ε
  constructor
  · rintro ⟨b,hb⟩
    exact le_of_mul_le_mul_left (hmatch.le.trans (hw.bound hb)) hm
  · intro h
    exact ⟨a, ha.1, fun j => (ha.2 j).trans h⟩

end
end Mhd.Certificates.Polynomial.SignedMoments

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Moments.strict_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Moments.strict_bound

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Moments.optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Moments.optimum
