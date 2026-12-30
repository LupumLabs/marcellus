import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRing

/-! # A visible cubic anywhere in the component pays for the whole component

With two transverse directions and one weak eigenaxis, the quantitative
bound uses an ordinary source moment at the observation. There is no
requirement that the field vanish at that point.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailFold

open Electrostatics Resolution Resolution.SplitScale Resolution.Component
open Resolution.BranchCone Resolution.BranchFold Resolution.BranchMoment
open Resolution.BranchPhysical JointTailComponent Set
open Conditioned (slope slope_pos scale_eq)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n r L M W d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y e : Space} {κ : ℝ}

theorem barrier (act : ∃ i, q i ≠ 0) (hx : x ∈ smallField p q (tau r))
    (a : Transverse p q x e L) (w : Weak p q x e M) (hd : 0 < d) (le : L+d ≤ M)
    (fold : Fold p q x e L d κ) (low : slope p q x ≤ (2:ℝ)^M * (κ * reach p x (L+d)))
    (fine : 2*M+26 ≤ 2^r) (edge : dist x y = reach p x (L+d)) :
    y ∉ smallField p q (tau r) := by
  intro hy
  have rp := reach_pos hx.1 (L+d)
  have step := JointTailRing.difference act hx le fine edge hy
  have short := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) le) (norm_nonneg _)).trans step
  have here : dist x x ≤ reach p x (L+d) := by rw [dist_self]; exact rp.le
  have line := chord act hx.1 a (BranchTrap.weaken w le) hd here edge.le
    (dist_pos.mp (edge.trans_gt rp)) short
  have bound := fold x y e here edge.le (axis w.1 d) line
  rw [w.1,mul_one,← dist_eq_norm y x,dist_comm y x,edge,
    inner_sub_right,← symmetric_fderiv_field hx.1 q] at bound
  have first := abs_real_inner_le_norm e (field p q y - field p q x)
  rw [w.1,one_mul] at first
  have last := abs_real_inner_le_norm (fderiv ℝ (field p q) x e) (y-x)
  rw [← dist_eq_norm y x,dist_comm y x,edge] at last
  rw [edge] at step
  have limit : κ * reach p x (L+d)^2 ≤ ‖field p q y - field p q x‖ +
      ‖fderiv ℝ (field p q) x e‖ * reach p x (L+d) := by
    linarith only [bound,(abs_le.mp first).2,(abs_le.mp last).1]
  have nonneg := mul_pos (slope_pos act hx.1) rp
  linarith only [mul_le_mul_of_nonneg_right low rp.le,mul_lt_mul_of_pos_right w.2 rp,
    mul_le_mul_of_nonneg_left limit (by positivity : (0:ℝ) ≤ 2^M),step,nonneg]

theorem positive (act : ∃ i, q i ≠ 0) (hx : x ∈ smallField p q (tau r))
    (a : Transverse p q x e L) (w : Weak p q x e (L+2*W+31))
    (big : slope p q x ≤ (2:ℝ)^W * (gap p x * moment p q x e e))
    (fine : 2*L+4*W+88 ≤ 2^r) : (cluster p q x r).encard ≤ 2 := by
  have le : L+(W+11) ≤ L+2*W+31 := by omega
  have fold := BranchCurvature.fold hx.1 w.1 big L
  have low := (BranchCurvature.budget hx.1 q L W).le
  have h := (slope_pos act hx.1).trans_le low
  have hk := pos_of_mul_pos_left (pos_of_mul_pos_right h (by positivity))
    (reach_pos hx.1 _).le
  refine local_count act hx.1 a (BranchTrap.weaken w le) (by omega) fold hk ?_
  intro y hy
  exact (JointTailRing.trapped hx
    (fun _ => barrier act hx a w (by omega) le fold low (by omega)) hy).le

theorem two (act : ∃ i, q i ≠ 0) (hx : x ∈ smallField p q (tau r))
    (w : Weak p q x e (L+2*W+31)) (test : Test p q x e L W)
    (fine : 2*L+4*W+88 ≤ 2^r) : (cluster p q x r).encard ≤ 2 := by
  obtain ⟨a,big⟩ := test
  rcases le_total 0 (moment p q x e e) with pos | neg
  · rw [abs_of_nonneg pos] at big
    exact positive act hx a w big fine
  rw [abs_of_nonpos neg,← negate] at big
  exact positive act hx (reverse a) (flip w) big fine

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailFold
