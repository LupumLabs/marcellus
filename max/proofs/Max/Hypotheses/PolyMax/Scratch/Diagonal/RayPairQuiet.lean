import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairSample

/-! # The entire central ball misses the relative derivative test

On the coincident array the Jacobian is independent of the split.
Multiplying it by a fixed power of two and by the spectator distance
cubed gives a bounded function on the closed half-ball. Strictness
persists there under joint perturbation of all sites and strengths.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairQuiet

open Electrostatics Conditioned Resolution.BranchCuspImplicit
open RayExposeExtend RayPairSplit RayPairSample
open Filter Topology Metric

set_option autoImplicit false
noncomputable section

variable {p : Fin 6 → Space} {q : Fin 6 → ℝ} {x : Space} {K : ℕ} {A : ℝ}

def core := closedBall (0:Space) (1/2)

def test (K : ℕ) (p : Fin 6 → Space) (q : Fin 6 → ℝ) (x : Space) :=
  2^K * ‖J p q x‖ * dist x (p 0)^3

def Quiet (K : ℕ) (p : Fin 6 → Space) (q : Fin 6 → ℝ) :=
  ∀ x ∈ core, test K p q x < |q 0|

theorem off (hx : x ∈ core) (i : Fin 6) : x ≠ P 0 i := by
  intro eq
  have hi := mem_closedBall.mp hx
  rw [eq,dist_comm] at hi
  linarith only [hi,(RayPairShield.radius i).1]

theorem local_test (away : ∀ i, x ≠ p i) (q : Fin 6 → ℝ) (K : ℕ) :
    ContinuousAt (fun w : Input 6 × Space => test K w.1.1 w.1.2 w.2) ((p,q),x) := by
  have a : Continuous (fun w : Input 6 × Space => dist w.2 (w.1.1 0)^3) := by fun_prop
  exact (continuousAt_const.mul (jac away q).norm).mul a.continuousAt

theorem baseline (K : ℕ) : ∀ᶠ A : ℝ in atTop, Quiet K (P 0) (Q A 0 0) := by
  have cont : ContinuousOn (test K (P 0) (Q 0 0 0)) core := by
    intro x hx
    exact ((local_test (off hx) (Q 0 0 0) K).comp
      (f := fun y => (data 0 0 0,y)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨c,le⟩ := ((isCompact_closedBall ..).image_of_continuousOn cont).bddAbove
  filter_upwards [eventually_gt_atTop c] with A ha
  intro x hx
  have h := (le ⟨x,hx,rfl⟩).trans_lt ha
  simp only [test,J,identical] at h
  rw [test,J,identical]
  simpa only [Q,Fin.cons_zero,add_zero,one_pow,mul_one,abs_neg] using
    h.trans_le (le_abs_self A)

theorem stable (h : Quiet K (P 0) (Q A 0 0)) :
    ∀ᶠ w in 𝓝 (data A 0 0), Quiet K w.1 w.2 := by
  have c : Continuous (fun w : Input 6 × Space => |w.1.2 0|) := by fun_prop
  have ok (x) (hx : x ∈ core) :
      ∀ᶠ w : Input 6 × Space in 𝓝 (data A 0 0,x), test K w.1.1 w.1.2 w.2 < |w.1.2 0| :=
    (local_test (off hx) (Q A 0 0) K).eventually_lt c.continuousAt (h x hx)
  exact (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    (P := fun a : Input 6 => fun y => test K a.1 a.2 y < |a.2 0|) ok

theorem fail (h : Quiet K p q) (hx : x ∈ core) (away : ∀ i, x ≠ p i)
    {L : ℕ} (le : L ≤ K) : 2^L * ‖J p q x‖ < slope p q x := by
  have hi := lt_div_iff₀ (pow_pos (dist_pos.mpr (away 0)) 3) |>.mpr (h x hx)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le) (norm_nonneg _))
      (hi.trans_le (Finset.single_le_sum (f := fun j => |q j| / dist x (p j)^3)
        (fun _ _ => by positivity) (Finset.mem_univ 0)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairQuiet
