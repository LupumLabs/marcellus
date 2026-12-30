import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePair

/-! # A positive tolerance depending only on the size and prescribed error

The factor 2(n−1) in the precision comes from the two potentially
external nodes per other site. A single fitted cone at a single
start is enough to exclude a separated endpoint with large share.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGuard

open Electrostatics Conditioned Resolution.SplitScale Finset RayShiftChoice
open RayShiftPivot RayRationalFrame JointWeak JointWeakDeletePair

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {a : Fin n} {δ τ : ℝ} {d : ℕ}

def base (n : ℕ) (δ : ℝ) := δ^6 / (8192 * n * RayShiftGrid.price n)

def cost (n : ℕ) (δ : ℝ) := δ^3 * ((base n δ)^2)^(n-1) / 1280000

theorem base_pos (n : ℕ) [NeZero n] (dp : 0 < δ) : 0 < base n δ := by
  have pn := paid n
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold base
  positivity

theorem pos (n : ℕ) [NeZero n] (dp : 0 < δ) : 0 < cost n δ := by
  have bp := base_pos n dp
  unfold cost
  positivity

theorem factor (off : ∀ i, x ≠ p i) (dp : 0 < δ) (one : δ ≤ 1) {b : Fin n}
    (sep : δ^6 * dist x (p a) ≤ dist (p a) (p b)) : base n δ ≤ apart p x a b := by
  have pp := paid n
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have lp : 0 < RayShiftMetric.large p x a b :=
    (dist_pos.mpr (off a)).trans_le (le_max_left ..)
  have tri : RayShiftMetric.large p x a b ≤ dist x (p a) + dist (p a) (p b) :=
    max_le (le_add_of_nonneg_right dist_nonneg) (dist_triangle ..)
  have low : δ^6 * RayShiftMetric.large p x a b ≤ 2 * dist (p a) (p b) := by
    apply le_trans (mul_le_mul_of_nonneg_left tri (pow_nonneg dp.le 6))
    rw [mul_add,two_mul]
    exact add_le_add sep (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ dp.le one))
  rw [base,RayShiftChoice.apart,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_assoc,mul_comm,mul_left_comm,show (8192:ℝ) = 4096*2 by norm_num]
    using mul_le_mul_of_nonneg_left low (show 0 ≤ 4096 * n * RayShiftGrid.price n by positivity)

theorem guard (off : ∀ i, x ≠ p i) (dp : 0 < δ) (one : δ ≤ 1)
    (sep : ∀ b, a ≠ b → δ^6 * dist x (p a) ≤ dist (p a) (p b)) :
    ((base n δ)^2)^(n-1) ≤ RayShiftMask.guard p x a (univ.erase a) := by
  have e : (univ.erase a).card = n-1 := by simp
  rw [← e,← prod_const,RayShiftMask.guard]
  exact prod_le_prod (fun _ _ => sq_nonneg _) fun j hj =>
    pow_le_pow_left₀ (base_pos n dp).le (factor off dp one (sep j (mem_erase.mp hj).1.symm)) _

theorem small (live : Live p q) (root : Equilibrium p q x) (tn : 0 ≤ τ)
    (dim : x ∈ weak p q τ d) (a : Fin n) :
    gap p x * |q a| / (1280000 * dist x (p a)^3) *
      RayShiftMask.guard p x a (univ.erase a) ≤ τ * (gap p x * slope p q x) := by
  obtain ⟨f,h,lo⟩ := dim
  obtain ⟨u,ready,rfl,chosen⟩ := RayShiftPivot.select h live
  have cap : pivot p q u x ≤ threshold p q τ d u.1 x :=
    (max_eq ready).trans_le (lo u.2.1 u.2.2.1)
  rw [threshold,root.2,PiLp.zero_apply,mul_zero,add_zero] at cap
  exact (RayShiftMoment.physical h chosen (ceiling ready) a).trans
    (cap.trans (mul_le_mul_of_nonneg_left (RayRationalField.upper q h) tn))

theorem refuse (live : Live p q) (root : Equilibrium p q x)
    (dp : 0 < δ) (one : δ ≤ 1) (tn : 0 ≤ τ) (tol : τ ≤ cost n δ)
    (dim : x ∈ weak p q τ d)
    (share : δ^3 * (slope p q x * dist x (p a)^3) < |q a|)
    (sep : ∀ b, a ≠ b → δ^6 * dist x (p a) ≤ dist (p a) (p b)) : False := by
  have gp := gap_pos root.1
  have rp := dist_pos.mpr (root.1 a)
  have sn : 0 ≤ slope p q x := sum_nonneg fun _ _ => by positivity
  have bp := base_pos n dp
  have low := guard root.1 dp one sep
  have bad := (small live root tn dim a).trans
    (mul_le_mul_of_nonneg_right tol (by positivity))
  refine (not_lt_of_ge bad) ?_
  calc
    _ = gap p x * (δ^3 * (slope p q x * dist x (p a)^3)) /
        (1280000 * dist x (p a)^3) * ((base n δ)^2)^(n-1) := by
          unfold cost; field_simp
    _ < gap p x * |q a| / (1280000 * dist x (p a)^3) * ((base n δ)^2)^(n-1) := by
          gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGuard
