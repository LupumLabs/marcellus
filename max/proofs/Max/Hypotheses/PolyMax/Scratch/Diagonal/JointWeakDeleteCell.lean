import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFamily
import Max.Hypotheses.PolyMax.Conditioned.Network

/-! # Canonical regions of the original field

Use the entire connected component at the relative force threshold
1024δ. If it stays in the half-gap ball of a weak root, that one
root pays the comparison on the whole frontier. Otherwise the same
component reaches the half-gap sphere while staying below threshold.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCell

open Electrostatics Conditioned JointWeakDeleteError Resolution.SplitScale
open JointWeakDeleteFamily Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y z : Space} {δ : ℝ}

def cell (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) :=
  connectedComponentIn (smallField p q (1024*δ))

def Short (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (x : Space) :=
  ∀ y ∈ cell p q δ x, dist x y ≤ gap p x / 2

theorem opened (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) :
    IsOpen (smallField p q (1024*δ)) :=
  (isOpen_smallField n _).preimage ((continuous_const (y := (p,q))).prodMk
    continuous_id)

theorem self (active : ∃ i, q i ≠ 0) (dp : 0 < δ) (root : Equilibrium p q x) :
    x ∈ cell p q δ x := by
  have := Resolution.Component.scale_positive active root.1
  exact mem_connectedComponentIn ⟨root.1,by rw [root.2,norm_zero]; positivity⟩

theorem outside (hy : y ∈ frontier (cell p q δ x)) :
    y ∉ smallField p q (1024*δ) := by
  intro hit
  have op : IsOpen (cell p q δ y) := (opened p q δ).connectedComponentIn
  obtain ⟨w,wc,wy⟩ := mem_closure_iff.mp hy.1 (cell p q δ y)
    op (mem_connectedComponentIn hit)
  have eq : cell p q δ x = cell p q δ y :=
    (connectedComponentIn_eq wy).trans (connectedComponentIn_eq wc).symm
  apply hy.2
  rw [eq,op.interior_eq]
  exact mem_connectedComponentIn hit

theorem nearby (off : ∀ i, x ≠ p i) (close : dist x y ≤ gap p x / 2) (q : Fin n → ℝ) :
    scale p q x ≤ 8 * scale p q y := by
  have away := offsite off close
  have g : gap p x ≤ 2 * gap p y := by
    obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist y (p i)
    rw [show gap p y = _ from e]
    exact (nearest p x i).trans (far close i)
  have cmp : slope p q x ≤ 4 * slope p q y := by
    unfold Conditioned.slope
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have xp := dist_pos.mpr (off i)
    have yp := dist_pos.mpr (away i)
    have bound : dist y (p i) ≤ 3/2 * dist x (p i) := by
      have h := dist_triangle y x (p i)
      rw [dist_comm y x] at h
      linarith [nearest p x i]
    have e : dist y (p i)^3 ≤ 4 * dist x (p i)^3 := by
      refine (pow_le_pow_left₀ yp.le bound 3).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans_eq (by ring)
  rw [scale_eq,scale_eq]
  have gx := gap_pos off
  have gy := gap_pos away
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  exact (mul_le_mul g cmp sn (by positivity)).trans_eq (by unfold gap; ring)

theorem protected_cell (active : ∃ i, q i ≠ 0) (dp : 0 < δ) (root : Equilibrium p q x)
    (short : Short p q δ x) : Protected p q δ x (cell p q δ x) := by
  have sub : closure (cell p q δ x) ⊆ closedBall x (gap p x / 2) :=
    closure_minimal (fun y hy => mem_closedBall.mpr ((dist_comm y x).trans_le (short y hy)))
      isClosed_closedBall
  have close (y) (hy : y ∈ closure (cell p q δ x)) : dist x y ≤ gap p x / 2 :=
    (dist_comm x y).trans_le (mem_closedBall.mp (sub hy))
  refine ⟨(opened p q δ).connectedComponentIn,close,?_⟩
  intro y hy
  have near := close y (frontier_subset_closure hy)
  have off := offsite root.1 near
  have lo : 1024*δ * scale p q y ≤ ‖field p q y‖ :=
    le_of_not_gt fun e => outside hy ⟨off,e⟩
  have cmp := nearby root.1 near q
  rw [scale_eq] at cmp
  change gap p x * slope p q x ≤ _ at cmp
  have py := Resolution.Component.scale_positive active off
  linarith only [lo,mul_le_mul_of_nonneg_left cmp dp.le,mul_pos dp py]

theorem escape (active : ∃ i, q i ≠ 0) (dp : 0 < δ) (root : Equilibrium p q x)
    (long : ¬ Short p q δ x) :
    ∃ y ∈ cell p q δ x, dist x y = gap p x / 2 := by
  unfold Short at long
  push Not at long
  obtain ⟨z,hz,far⟩ := long
  exact isPreconnected_connectedComponentIn.intermediate_value (self active dp root) hz
    (continuous_const.dist continuous_id).continuousOn
    (show gap p x / 2 ∈ Icc (dist x x) (dist x z) from
      ⟨by rw [dist_self]; exact half_pos (gap_pos root.1) |>.le,far.le⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCell
