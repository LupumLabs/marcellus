import Max.Hypotheses.PolyMax.Balance.Lattice.Field
import Max.Hypotheses.PolyMax.Balance.Lattice.Windows

/-! # A pair identity for the full lattice field

Allow arbitrary strengths on the row. Off the sites the two normal
components factor through the total weight and a continuous correction
that depends only on the background. This correction stays positive
near the origin for amplitudes close to their nominal values.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

variable {m : ℕ}

def array (s : ℝ) (u : ℝ × ℝ) (r : Fin m → ℝ) : Fin 4 ⊕ Fin m → ℝ :=
  Sum.elim ![-(3*√3*u.1),-(3*√3*u.1),12*√3*amplitude s u,12*√3*amplitude s u] r

theorem uniform (m : ℕ) (s : ℝ) (u : ℝ × ℝ) :
    array s u (fun _ : Fin m => (2/31)*s^3) = charges m s u := rfl

def gross (s : ℝ) (u : ℝ × ℝ) (r : Fin m → ℝ) (x : Space) :=
  ∑ i, weight (sites m s) (array s u r) x i

def pair (a b : ℝ) : ℝ := (a^2+a*b+b^2) / ((a+b) * a^3 * b^3)

def correction (s : ℝ) (u : ℝ × ℝ) (x : Space) : ℝ :=
  8 * (3*√3*u.1) * pair (dist x (background 0)) (dist x (background 1)) -
  32 * (12*√3*amplitude s u) * pair (dist x (background 2)) (dist x (background 3))

private theorem pair_diff {x : Space} {p q : Space}
    (ne : x ≠ p) (neq : x ≠ q) (h : q 0 = -p 0) (a : q 1 = p 1) (b : q 2 = p 2) :
    1 / dist x p ^ 3 - 1 / dist x q ^ 3 = 4 * p 0 * x 0 * pair (dist x p) (dist x q) := by
  have hp := dist_pos.mpr ne
  have hq := dist_pos.mpr neq
  have eq : dist x q ^ 2 - dist x p ^ 2 = 4 * p 0 * x 0 := by
    simp [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,h,a,b]
    ring
  rw [← eq,pair]
  field_simp
  ring

variable {s : ℝ} {u : ℝ × ℝ} {x : Space}

theorem factor (u : ℝ × ℝ) (r : Fin m → ℝ) (away : ∀ i, x ≠ sites m s i) :
    field (sites m s) (array s u r) x 0 = x 0 * (gross s u r x + correction s u x) ∧
    field (sites m s) (array s u r) x 2 = x 2 * gross s u r x := by
  have e : ∀ i, x ≠ background i := fun i => away (.inl i)
  have f := pair_diff (e 0) (e 1) rfl rfl rfl
  have g := pair_diff (e 2) (e 3) (by norm_num [background]) rfl rfl
  norm_num [background] at f g
  rw [field_eq,PiLp.sub_apply,PiLp.sub_apply,sum_coord,sum_coord]
  simp only [PiLp.smul_apply,smul_eq_mul,flat,mul_zero,Finset.sum_const_zero,sub_zero]
  change gross s u r x * x 0 - _ = _ ∧ gross s u r x * x 2 = _
  refine ⟨?_,mul_comm _ _⟩
  rw [Fintype.sum_sum_type,Fin.sum_univ_four]
  norm_num [weight,sites,array,background,point,correction]
  have sq : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination 3 * √3 * u.1 * √2 * f - 12 * √3 * amplitude s u * (2*√2) * g +
    (12 * √3 * u.1 * x 0 *
      pair (dist x !₂[√2,-1,0]) (dist x !₂[-√2,-1,0]) -
    192 * √3 * amplitude s u * x 0 *
      pair (dist x !₂[2*√2,-2,0]) (dist x !₂[-(2*√2),-2,0])) * sq

theorem correction_point (s : ℝ) (u z : ℝ × ℝ) :
    correction s u (point s z) = slope s u z := by
  rw [correction,dist_near _ _ (Or.inl rfl),dist_near _ _ (Or.inr rfl),
    dist_far _ _ (Or.inl rfl),dist_far _ _ (Or.inr rfl)]
  have e (r : ℝ) (hr : 0 < r) : pair r r = 3 / (2 * r^5) := by
    unfold pair
    field_simp
    ring
  have d := near_pos s z
  have f := far_pos s z
  rw [e _ (by positivity),e _ (by positivity),mul_pow,mul_pow,mul_pow,slope]
  have sq : (√3)^5 = 9 * √3 := by
    rw [show (5:ℕ) = 2*2+1 by rfl,pow_succ,pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [sq]
  field_simp
  ring

theorem correction_zero : correction 0 (1,0) 0 = 2 := by
  have e : point 0 0 = 0 := by ext i; fin_cases i <;> simp [point]
  simpa only [e] using (correction_point 0 (1,0) 0).trans (by norm_num [slope,amplitude])

theorem smooth_correction (s : ℝ) (u : ℝ × ℝ) (ne : ∀ i, x ≠ background i) :
    ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × Space => correction p.1.1 p.1.2 p.2)
      ((s,u),x) := by
  have smooth (i j : Fin 4) : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × Space =>
      pair (dist p.2 (background i)) (dist p.2 (background j))) ((s,u),x) := by
    have a : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × Space => dist p.2 (background i)) ((s,u),x) :=
      contDiffAt_id.snd.dist ℝ contDiffAt_const (ne i)
    have b : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × Space => dist p.2 (background j)) ((s,u),x) :=
      contDiffAt_id.snd.dist ℝ contDiffAt_const (ne j)
    exact (((a.pow 2).add (a.mul b)).add (b.pow 2)).div
      (((a.add b).mul (a.pow 3)).mul (b.pow 3))
      (mul_ne_zero (mul_ne_zero (add_pos (dist_pos.mpr (ne i)) (dist_pos.mpr (ne j))).ne'
        (pow_ne_zero _ (dist_ne_zero.mpr (ne i)))) (pow_ne_zero _ (dist_ne_zero.mpr (ne j))))
  unfold correction amplitude
  exact ((ContDiffAt.mul (by fun_prop) (smooth 0 1))).sub
    (ContDiffAt.mul (by fun_prop) (smooth 2 3))

end
end Max.Hypotheses.PolyMax.Balance.Lattice
