import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCross

/-! # Local signed cost for a moving observation

A plan is chosen at the original equilibrium and kept fixed inside
a ball of radius at most one quarter of the gap. Its cost is the
sum of the residual unsigned slope and the inverse-fourth edge cost.
There is no dependence on the number of transfers.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedCost

open Electrostatics Resolution.SplitScale RaySignedPlan RaySignedPair RayMomentField
open Conditioned (slope)
open Finset

set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {x y : Space}

def cost (p : Fin n → Space) (u : Fin n → ℝ) (T : Plan n l) (x : Space) :=
  slope p u x + edges p T x 3

theorem nn (p : Fin n → Space) (u : Fin n → ℝ) (T : Plan n l) (x : Space) :
    0 ≤ cost p u T x :=
  add_nonneg (sum_nonneg fun _ _ => by positivity) (RayMomentField.nonneg ..)

def empty (n : ℕ) : Plan n 0 :=
  ⟨Fin.elim0,Fin.elim0,Fin.elim0⟩

theorem zero (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    add q (empty n) = q ∧ cost p q (empty n) x = slope p q x := by
  constructor
  · ext i
    simp [add]
  simp [cost,edges]

variable [NeZero n]

theorem compare (near : dist x y ≤ gap p x / 4) (i : Fin n) :
    dist x (p i) ≤ 4/3 * dist y (p i) := by
  linarith only [dist_triangle x y (p i),near,nearest p x i]

theorem safe (off : ∀ i, x ≠ p i) (near : dist x y ≤ gap p x / 4) : ∀ i, y ≠ p i := by
  intro i
  exact dist_pos.mp (by linarith only [dist_pos.mpr (off i),compare near i])

theorem gaps (off : ∀ i, x ≠ p i) (near : dist x y ≤ gap p x / 4) :
    gap p y ≤ 2 * gap p x ∧ gap p x ≤ 2 * gap p y := by
  have gp := gap_pos off
  have gy := gap_pos (safe off near)
  constructor
  · obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty fun i => dist x (p i)
    have ti := dist_triangle y x (p i)
    rw [dist_comm y x] at ti
    linarith only [show gap p x = _ from hi,ti,near,gp,nearest p y i]
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty fun i => dist y (p i)
  linarith only [show gap p y = _ from hi,compare near i,nearest p x i,gy]

omit [NeZero n] in
private theorem ratio {r s t : ℝ} (rp : 0 < r) (sp : 0 < s) (le : r ≤ 4/3*s)
    (tn : 0 ≤ t) {k : ℕ} (small : k = 3 ∨ k = 4) : t / s^k ≤ 4*(t/r^k) := by
  have cmp : r^k ≤ 4*s^k := by
    refine (pow_le_pow_left₀ rp.le le k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by rcases small with rfl|rfl <;> norm_num) (by positivity)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left cmp tn).trans_eq (by ring)

theorem local_cost (off : ∀ i, x ≠ p i) (near : dist x y ≤ gap p x / 4)
    (u : Fin n → ℝ) (T : Plan n l) : cost p u T y ≤ 4 * cost p u T x := by
  have oy := safe off near
  rw [cost,cost,mul_add,Conditioned.slope,Conditioned.slope,edges,edges,mul_sum,mul_sum]
  refine add_le_add (sum_le_sum fun i _ => ratio (dist_pos.mpr (off i))
    (dist_pos.mpr (oy i)) (compare near i) (abs_nonneg _) (Or.inl rfl)) (sum_le_sum ?_)
  intro j _
  have xa := dist_pos.mpr (off (T.left j))
  have xb := dist_pos.mpr (off (T.right j))
  have ya := dist_pos.mpr (oy (T.left j))
  have yb := dist_pos.mpr (oy (T.right j))
  refine ratio (lt_min xa xb) (lt_min ya yb) ?_ (by positivity) (Or.inr rfl)
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4/3)]
  exact min_le_min (compare near _) (compare near _)

theorem step (off : ∀ i, x ≠ p i) (T : Plan n l) :
    gap p x * edges p T x 4 ≤ edges p T x 3 := by
  rw [edges,edges,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have rp : 0 < radius x (p (T.left i)) (p (T.right i)) :=
    lt_min (dist_pos.mpr (off _)) (dist_pos.mpr (off _))
  have le : gap p x ≤ radius x (p (T.left i)) (p (T.right i)) :=
    le_min (nearest p x _) (nearest p x _)
  refine (mul_le_mul_of_nonneg_right le (by positivity :
    0 ≤ |T.strength i| * dist (p (T.left i)) (p (T.right i)) /
      radius x (p (T.left i)) (p (T.right i)) ^ (4+1))).trans_eq ?_
  rw [pow_succ _ 4,mul_div_assoc',mul_comm (radius ..),mul_div_mul_right _ _ rp.ne']

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedCost
