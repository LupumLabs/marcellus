import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # A distant regular tetrahedron

Each new site contributes unit inverse-cube weight in the limit.
The constant and linear parts of the field cancel. Rationalizing
the distance difference gives a smooth formula at inverse radius zero.
-/

namespace Max.Hypotheses.PolyMax.Tetrahedron

open Electrostatics
set_option autoImplicit false
noncomputable section

def vertex : Fin 4 → Space :=
  ![!₂[1,1,1], !₂[1,-1,-1], !₂[-1,1,-1], !₂[-1,-1,1]]

def L : ℝ := Real.sqrt 3

theorem pos : 0 < L := by unfold L; positivity

theorem norm_vertex (i : Fin 4) : ‖vertex i‖ = L := by
  rw [← sq_eq_sq₀ (norm_nonneg _) pos.le, EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> norm_num [vertex, L, Fin.sum_univ_succ]

theorem distinct : Function.Injective vertex := by
  intro i j e
  have first := congrArg (fun x : Space => x 0) e
  have second := congrArg (fun x : Space => x 1) e
  fin_cases i <;> fin_cases j <;> norm_num [vertex] at *

private theorem center : ∑ i, vertex i = 0 := by
  ext j
  fin_cases j <;> norm_num [vertex, Fin.sum_univ_succ]

def distance (i : Fin 4) (t : ℝ) (x : Space) := dist (t • x) (vertex i)

theorem distance_zero (i : Fin 4) (x : Space) : distance i 0 x = L := by
  simp [distance, norm_vertex]

theorem smooth_distance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → ℝ} {x : E → Space} {z : E} (i : Fin 4)
    (ht : ContDiffAt ℝ 1 t z) (hx : ContDiffAt ℝ 1 x z) (hz : t z = 0) :
    ContDiffAt ℝ 1 (fun y => distance i (t y) (x y)) z := by
  refine (ht.smul hx).dist ℝ contDiffAt_const ?_
  change t z • x z ≠ vertex i
  simpa only [Pi.smul_apply, hz, zero_smul, ne_eq, eq_comm] using
    (norm_pos_iff.mp ((norm_vertex i).symm ▸ pos) : vertex i ≠ 0)

private def correction (i : Fin 4) (t : ℝ) (x : Space) :=
  let d := distance i t x
  (t * inner ℝ x x - 2 * inner ℝ x (vertex i)) *
    (d^2 + L*d + L^2) / ((d+L)*d^3)

def extra (t : ℝ) (x : Space) : Space :=
  ∑ i, ((L / distance i t x)^3 • x + correction i t x • vertex i)

theorem extra_zero (x : Space) : extra 0 x = 0 := by
  have h := pos
  have hs : L^2 = 3 := Real.sq_sqrt (by norm_num)
  have c (i) : correction i 0 x = -inner ℝ x (vertex i) := by
    simp only [correction, distance_zero, zero_mul, zero_sub]
    field_simp
    ring_nf
    rw [hs]
    ring
  simp only [extra, c, distance_zero, div_self h.ne', one_pow, one_smul]
  ext j
  fin_cases j <;>
    simp [Fin.sum_univ_succ, vertex, PiLp.inner_apply, RCLike.inner_apply] <;> ring

theorem smooth_extra (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry extra) (0,x) := by
  have h := pos
  unfold Function.uncurry extra
  refine ContDiffAt.sum (s := Finset.univ) fun i _ => ?_
  have hd := smooth_distance (z := ((0 : ℝ),x)) i contDiffAt_fst contDiffAt_snd rfl
  have hxx : ContDiffAt ℝ 1 (fun y : ℝ × Space => inner ℝ y.2 y.2) (0,x) :=
    contDiffAt_snd.inner ℝ contDiffAt_snd
  have hxu : ContDiffAt ℝ 1 (fun y : ℝ × Space => inner ℝ y.2 (vertex i)) (0,x) :=
    contDiffAt_snd.inner ℝ contDiffAt_const
  have hd0 : distance i 0 x = L := distance_zero ..
  unfold correction
  dsimp only
  fun_prop (disch := simp only [hd0]; positivity)

def sites (t : ℝ) (i : Fin 4) : Space := t⁻¹ • vertex i

def strengths (t : ℝ) (_ : Fin 4) : ℝ := (L/t)^3

theorem weight_eq {t : ℝ} (ht : 0 < t) (x : Space) (i : Fin 4) :
    weight (sites t) (strengths t) x i = (L / distance i t x)^3 := by
  have eq : distance i t x = t * dist x (sites t i) := by
    have h := norm_smul t (x - sites t i)
    rw [Real.norm_of_nonneg ht.le, smul_sub, sites, smul_inv_smul₀ ht.ne'] at h
    exact h.trans (by rw [dist_eq_norm]; rfl)
  rw [weight, strengths, eq, ← div_pow, div_div]

theorem field_eq_extra {t : ℝ} (ht : 0 < t) (x : Space)
    (away : ∀ i, 0 < distance i t x) :
    field (sites t) (strengths t) x = extra t x := by
  have hL := pos
  have corr (i) : correction i t x = t⁻¹ - (L / distance i t x)^3 * t⁻¹ := by
    have hd := away i
    have base : distance i t x ^ 2 - L^2 =
        t * (t * inner ℝ x x - 2 * inner ℝ x (vertex i)) := by
      rw [distance, dist_eq_norm, norm_sub_sq_real, norm_vertex, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    unfold correction
    dsimp only
    field_simp
    linear_combination -(distance i t x ^ 2 + L * distance i t x + L ^ 2) * base
  rw [field, ← add_zero (∑ i, _), ← smul_zero t⁻¹, ← center, Finset.smul_sum,
    ← Finset.sum_add_distrib, extra]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight_eq ht, sites, smul_sub, smul_smul, corr, sub_smul]
  abel

end
end Max.Hypotheses.PolyMax.Tetrahedron
