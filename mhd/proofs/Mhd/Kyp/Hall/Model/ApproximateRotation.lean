import Mhd.Kyp.Hall.Model.Cycle
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Rate bounds from approximate rotations on a Hall cycle

A pair of live tests need only rotate exactly on the first two channels.
The weak performance penalty bounds the remaining error by completing
squares, with no norm bound on the storage. Skewness removes the shift
by the reference storage from the weighted pair.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle

variable {m : ℕ} [NeZero (2*m)]

theorem C_skew (f g : Field m) : f ⬝ᵥ C g = -(C f ⬝ᵥ g) := by
  have shift (a b : Field m) :
      ∑ i, a i * b (i+1) = ∑ i, a (i-1) * b i := by
    apply Fintype.sum_equiv (Equiv.addRight 1)
    intro i
    simp
  simp only [dotProduct, C, mul_div_assoc', div_mul_eq_mul_div, mul_sub, sub_mul,
    ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [shift f g]
  simp_rw [mul_comm (f (_ + 1)) (g _), mul_comm (f _) (g (_ - 1))]
  rw [shift g f]
  ring

private theorem H_symm (c : ℝ) (f g : Field m) : f ⬝ᵥ H c g = g ⬝ᵥ H c f := by
  simp only [H, dotProduct_neg, C_skew, neg_neg]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The real cycle generator is skew even on the full ambient space. -/
theorem generator_orthogonal (c : ℝ) (x : State m) : x ⬝ᵥ G c x = 0 := by
  let f (k : Fin 4) : Field m := fun i => x (k,i)
  have expand : x ⬝ᵥ G c x =
      f 0 ⬝ᵥ (C (f 1) - H c (f 2)) + f 1 ⬝ᵥ C (f 0) +
      f 2 ⬝ᵥ (C (f 3) + H c (f 0)) + f 3 ⬝ᵥ C (f 2) := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    rfl
  rw [expand, dotProduct_sub, dotProduct_add, H_symm c (f 0) (f 2),
    C_skew (f 0), C_skew (f 2), dotProduct_comm (C (f 0)), dotProduct_comm (C (f 2))]
  ring

/-- Precisely the channels controlled by the square penalty. -/
def Penalized (r : State m) : Prop :=
  ∀ i, r (0,i) = 0 ∧ r (1,i) = 0

omit [NeZero (2*m)] in
theorem square_bound (x b r : State m) (hr : Penalized r) (t : ℝ) :
    t * ((b - (6/5 : ℝ) • x) ⬝ᵥ r) ≤
    15/4 * ∑ i, ((b (2,i) - 6/5*x (2,i))^2 + (b (3,i) - 6/5*x (3,i))^2)
    + t^2/15 * (r ⬝ᵥ r) := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm, Finset.sum_comm (f := fun k i => r (k,i) * r (k,i))]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    (hr i).1, (hr i).2, mul_zero, zero_add]
  linarith only [sq_nonneg (15 * (b (2,i) - 6/5*x (2,i)) - 2*t*r (2,i)),
    sq_nonneg (15 * (b (3,i) - 6/5*x (3,i)) - 2*t*r (3,i))]

/-- Split the action into a part retained exactly and a residual paid for
by the performance penalty. -/
theorem Weak.test_bound {c l d : ℝ} {B : Storage m} (hw : Weak c l B)
    {x u r : State m} (hx : Live x) (hr : Penalized r)
    (hg : (4 : ℝ) • G c x = u + d • r) :
    0 ≤ supply x + l * (((B *ᵥ x) - (6/5 : ℝ) • x) ⬝ᵥ u) +
      (l*d)^2/15 * (r ⬝ᵥ r) := by
  have h := square_bound x (B *ᵥ x) r hr (l*d)
  have he := congrArg (fun v => ((B *ᵥ x) - (6/5 : ℝ) • x) ⬝ᵥ v) hg
  simp only [dotProduct_add, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    generator_orthogonal] at he h ⊢
  have test := hw x hx
  unfold performance at test
  linarith only [h, test, congrArg (l * ·) he]

/-- An approximate two-state rotation gives a storage-independent rate bound.
The defect scale `d` is factored out of both residuals. -/
theorem Weak.rotation_bound {c l z d : ℝ} {B : Storage m}
    (hw : Weak c l B) (hs : LiveSymm B) (hz : 0 ≤ z)
    {x y r s : State m} (hx : Live x) (hy : Live y) (hr : Penalized r) (ht : Penalized s)
    (gx : (4 : ℝ) • G c x = y + d • r)
    (gy : (4 : ℝ) • G c y = (-z) • x + d • s) :
    -15 * (z * supply x + supply y) ≤ (l*d)^2 * (z * (r ⬝ᵥ r) + s ⬝ᵥ s) := by
  have h := mul_nonneg hz (Weak.test_bound hw hx hr gx)
  have k := Weak.test_bound hw hy ht gy
  simp only [dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (B *ᵥ y) x, hs x y hx hy, dotProduct_comm y x] at h k
  linarith only [h,k]

end
end Mhd.Kyp.Hall.Model.Cycle
