import Navier.Analysis.ShearFourierForm
import Navier.Analysis.ShearFourierEquation
import Navier.Analysis.ShearFourierMajorantProduction
import Navier.Analysis.ShearFourierEmbed

/-!
# Three-dimensional linear tests of the plane evolution

The full linear rate preserves the plane. Its projection there is
exactly the forward heat and shift rate. Moving the two shifts to the
other factor reverses each translation and gives the backward equation.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (x : Form) (y : Trajectory T) (s : Icc (0 : ℝ) T)

private theorem plane_linear (k : K) :
    linearRate x.val (0,k) = (-d k) • x.val (0,k) + (-6 : ℝ) •
      !₂[x.val (0,k-(0,1)) 2 + x.val (0,k+(0,1)) 2, 0, 0] := by
  have h (z : ℂ) : (!₂[z,0,0] : Vec) = EuclideanSpace.single 0 z := by
    ext i
    fin_cases i <;> simp
  simp [linearRate, weight_plane, h, sub_eq_add_neg]

private theorem plane_real (k : K) : x.val (0,-k) = reflect (x.val (0,k)) := by
  rw [form_real]
  simp

private theorem plane_linear_neg (k : K) :
    linearRate x.val (0,-k) = reflect (linearRate x.val (0,k)) := by
  have hr (z : ℂ) : reflect !₂[z, 0, 0] = !₂[star z, 0, 0] := by
    ext i
    fin_cases i <;> simp [reflect_apply]
  rw [plane_linear, plane_linear, map_add, map_smul, map_smul, hr,
    show d (-k) = d k by simp [d], show -k - (0,1) = -(k + (0,1)) by abel,
    show -k + (0,1) = -(k - (0,1)) by abel, plane_real, plane_real, plane_real,
    reflect_apply, reflect_apply, star_add, add_comm (star _)]

private theorem signed_sum (w : Vec) (j : Wave) :
    HasSum (fun l => ⟪if l = j then w else 0, linearRate x.val l⟫_ℝ)
      ⟪w, linearRate x.val j⟫_ℝ := by
  refine (hasSum_ite_eq j ⟪w, linearRate x.val j⟫_ℝ).congr_fun fun l => ?_
  by_cases hl : l = j <;> simp [hl]

theorem diffusion_atom (k : K) :
    diffusion x (atom k (coeff k y.val s)) = linRow x.val y.val s k := by
  have ht : Transverse y.val := y.property.2
  let z := coeff k y.val s
  have h := ((signed_sum x z (0,k)).add (signed_sum x (reflect z) (0,-k))).mul_left (1/2 : ℝ)
  rw [plane_linear_neg, reflect_inner, ← two_mul, ← mul_assoc, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul, real_inner_comm] at h
  rw [linRow_eq_linearRate]
  refine (diffusion_sum x _).unique ((h.div_const 2).congr_fun fun l => ?_)
  rw [atom_apply, ht.coeff_apply, real_inner_smul_left, inner_add_left, one_div]

theorem diffusion_test :
    HasSum (linRow x.val y.val s) (diffusion x (insert s y)) := by
  have h := plane_sum _ (diffusion_sum x (insert s y)) fun l hl => by simp [insert_apply, hl]
  refine h.congr_fun fun k => ?_
  rw [linRow_eq_linearRate, real_inner_comm, insert_apply, if_pos rfl]

private theorem plane_projected (k : K) :
    proj k (linearRate x.val (0,k)) = (-d k) • x.val (0,k) +
      (edge false k (x.val (0,k-(0,1))) + edge false k (x.val (0,k+(0,1)))) := by
  have he (u v : ℂ) : (!₂[u+v,0,0] : Vec) = !₂[u,0,0] + !₂[v,0,0] := by
    ext i
    fin_cases i <;> simp
  rw [plane_linear, he, smul_add, map_add, map_smul, form_proj, map_add, edge_false, edge_false]

private theorem insert_off (l : Wave) (hl : l.1 ≠ 0) :
    linearRate (insert s y).val l = 0 := by
  have hz : (EuclideanSpace.single 0 0 : Vec) = 0 := by ext i; simp
  simp [linearRate, insert_apply, hl, hz]

private theorem rate_plane (b : Bool) (k : K) :
    rate b y.val 0 k s = heatDir b • ((-d k) • coeff k y.val s +
      (edge b k (coeff (k-(0,1)) y.val s) + edge b k (coeff (k+(0,1)) y.val s))) := by
  simp [rate, shift_apply, decode_apply]

private theorem project_right (k : K) (v : Vec) :
    ⟪x.val (0,k), proj k v⟫_ℝ = ⟪x.val (0,k), v⟫_ℝ := by
  rw [real_inner_vec, real_inner_vec, ← proj_inner, form_proj]

theorem diffusion_forward :
    HasSum (dtRow x.val (rate false y.val 0) s) (diffusion (insert s y) x) := by
  have h := plane_sum _ (diffusion_sum (insert s y) x) fun l hl => by
    rw [insert_off y s l hl, inner_zero_right, zero_div]
  refine h.congr_fun fun k => ?_
  rw [dtRow, ← project_right x k (linearRate _ _), plane_projected, rate_plane]
  simp [insert_apply, heatDir]

private abbrev step : K := (0,1)

private def link (j k : K) : ℝ :=
  ⟪x.val (0,k), edge true k (coeff (k+j) y.val s)⟫_ℝ / 2

private theorem shift_series (e : K ≃ K) : Summable fun k => ‖y.val (e k)‖ :=
  e.summable_iff.mpr (series_summable y.val)

private theorem link_le (u v : Vec) (k : K) {M N : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ N) :
    ‖⟪u, edge true k v⟫_ℝ / 2‖ ≤ 3 * M * N := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he := (edge_le true k v).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have ha := (abs_real_inner_le_norm u (edge true k v)).trans
    (mul_le_mul hu he (norm_nonneg _) ((norm_nonneg _).trans hu))
  linarith only [ha]

private theorem link_summable (j : K) : Summable (link x y s j) := by
  let M := Real.sqrt (∑' l, ‖x.val l‖^2)
  have hM (k : K) : ‖x.val (0,k)‖ ≤ M :=
    Real.le_sqrt_of_sq_le ((form_energy x).le_tsum (0,k) fun _ _ => sq_nonneg _)
  refine ((shift_series y (Equiv.addRight j)).mul_left (3 * M)).of_norm_bounded fun k => ?_
  exact link_le _ _ k (hM k) (((coeff (k+j) y.val).norm_coe_le_norm s).trans (coeff_le _ _))

private theorem transpose (k j : K) :
    ⟪edge false k (x.val (0,j)), coeff k y.val s⟫_ℝ =
      ⟪x.val (0,j), edge true j (coeff k y.val s)⟫_ℝ := by
  have ht : Transverse y.val := y.property.2
  rw [real_inner_vec, real_inner_vec,
    edge_inner (form_proj x j) (ht.coeff_apply k s)]

private theorem lin_links (k : K) :
    linRow x.val y.val s k =
      (-d k) * ⟪x.val (0,k), coeff k y.val s⟫_ℝ / 2 +
        link x y s step (k-step) + link x y s (-step) (k+step) := by
  have ht : Transverse y.val := y.property.2
  have hp (v : Vec) : ⟪v, coeff k y.val s⟫_ℝ = ⟪proj k v, coeff k y.val s⟫_ℝ := by
    rw [real_inner_vec, real_inner_vec, proj_inner, ht.coeff_apply]
  rw [linRow_eq_linearRate, hp, plane_projected, inner_add_left, real_inner_smul_left,
    inner_add_left, transpose, transpose]
  simp only [link, sub_add_cancel, add_neg_cancel_right, step]
  ring

private theorem adjoint_links (k : K) :
    dtRow x.val (rate true y.val 0) s k =
      -((-d k) * ⟪x.val (0,k), coeff k y.val s⟫_ℝ / 2 +
        link x y s step k + link x y s (-step) k) := by
  rw [dtRow, rate_plane]
  simp only [link, step, heatDir, ↓reduceIte, real_inner_smul_right, inner_add_right,
    ← sub_eq_add_neg]
  ring

theorem diffusion_backward :
    HasSum (dtRow x.val (rate true y.val 0) s) (-diffusion x (insert s y)) := by
  have hm := (link_summable x y s step).hasSum
  have hp := (link_summable x y s (-step)).hasSum
  have h := (((((diffusion_test x y s).sub ((Equiv.addRight step).hasSum_iff.mpr hp)).sub
    ((Equiv.subRight step).hasSum_iff.mpr hm)).add hm).add hp).neg
  rw [sub_add_cancel, sub_add_cancel] at h
  refine h.congr_fun fun k => ?_
  rw [adjoint_links, lin_links]
  simp only [Function.comp_apply, show (Equiv.addRight step) k = k + step from rfl,
    Equiv.subRight_apply,
    add_sub_cancel_right]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.diffusion_atom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.diffusion_atom

/-- info: 'Navier.Shear.Nonlinear.Fourier.diffusion_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.diffusion_test

/-- info: 'Navier.Shear.Nonlinear.Fourier.diffusion_forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.diffusion_forward

/-- info: 'Navier.Shear.Nonlinear.Fourier.diffusion_backward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.diffusion_backward
