import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisFrame
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxPlane

/-! # Normalizing the marks and the strict side

An oriented frame determines Cartesian coordinates with the marks at (1,0)
and (-1,0) and the chosen side above the horizontal axis. The scale is half
the distance between the marks. We transport any genuine in-plane maximum to
the fixed coordinate plane, keeping all strengths unchanged. The two field
components gain a factor L² and the planar Hessian gains a factor L³.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableChart

open Electrostatics Challenge Offplane Ridge RidgeFar RidgeAxisFrame RidgeBoxPlane Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n} {v e X Y : Space}
  {b : ℝ} (A : Axes p i l v e b)

/-- The coordinate map, restricted below to the given plane. -/
def chart (X : Space) := pt (A.offset X / A.L) (A.height X / A.L)

/-- A tangent vector expressed in the original physical plane. -/
def spread (s t : ℝ) := s • A.w + t • A.u

theorem spread_norm (s t : ℝ) : ‖spread A s t‖ ^ 2 = ‖pt s t‖ ^ 2 := by
  have ort : ⟪A.w, A.u⟫ = 0 := (real_inner_comm _ _).trans A.orth
  rw [spread, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ort,
    norm_smul, norm_smul, A.unit, A.up, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
    sq_abs, sq_abs, pt_norm]
  ring

theorem spread_plane (s t : ℝ) : ⟪v, spread A s t⟫ = 0 := by
  simp [spread, inner_add_right, real_inner_smul_right, A.tangent, A.vertical]

theorem recover (on : ⟪v, X⟫ = b) : A.o + spread A (A.offset X) (A.height X) = X := by
  obtain ⟨t, rfl⟩ := Side.place_surj A.f.unit A.f.level A.f.distinct A.f.tangent A.f.perp
    A.f.nonzero on
  have eq : Side.place p i l e t = A.o + (-t.1 * A.L) • A.w + (t.2 * ‖e‖) • A.u := by
    rw [Side.place, A.left, A.right, mul_smul t.2, A.align]
    module
  have ort : ⟪A.w, A.u⟫ = 0 := (real_inner_comm _ _).trans A.orth
  rw [eq]
  simp only [Axes.offset, Axes.height, add_assoc, add_sub_cancel_left, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, A.unit, A.up, A.orth, ort, one_pow,
    mul_one, mul_zero, add_zero, zero_add, spread]

theorem distance (hx : ⟪v, X⟫ = b) (hy : ⟪v, Y⟫ = b) :
    dist X Y = A.L * dist (chart A X) (chart A Y) := by
  have diff : X - Y = spread A (A.offset X - A.offset Y) (A.height X - A.height Y) := by
    calc
      _ = (A.o + spread A (A.offset X) (A.height X)) -
          (A.o + spread A (A.offset Y) (A.height Y)) := by rw [recover A hx, recover A hy]
      _ = _ := by unfold spread; module
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg A.pos.le dist_nonneg)).mp
  rw [dist_eq_norm, diff, spread_norm, pt_norm, mul_pow, chart, chart, RidgeBoxPlane.dist_sq, sep]
  have hn := A.pos.ne'
  field_simp

theorem same (hx : ⟪v, X⟫ = b) (hy : ⟪v, Y⟫ = b) :
    chart A X = chart A Y ↔ X = Y := by
  constructor
  · intro h
    apply dist_eq_zero.mp
    rw [distance A hx hy, h, dist_self, mul_zero]
  exact congrArg (chart A)

theorem dot (X Y : Space) (s t : ℝ) :
    ⟪X - Y, spread A s t⟫ = A.L * ⟪chart A X - chart A Y, pt s t⟫ := by
  rw [chart, chart, pt_sub, pt_inner, spread, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  simp only [Axes.offset, Axes.height, inner_sub_left]
  have hn := A.pos.ne'
  field_simp
  ring

theorem left : chart A (p i) = pt 1 0 := by
  have ort : ⟪A.w, A.u⟫ = 0 := (real_inner_comm _ _).trans A.orth
  rw [chart, A.offset_left, div_self A.pos.ne', Axes.height, A.left, add_sub_cancel_left,
    real_inner_smul_left, ort, mul_zero, zero_div]

theorem right : chart A (p l) = pt (-1) 0 := by
  have ort : ⟪A.w, A.u⟫ = 0 := (real_inner_comm _ _).trans A.orth
  rw [chart, A.offset_right, neg_div, div_self A.pos.ne', Axes.height, A.right, sub_right_comm,
    sub_self, zero_sub, inner_neg_left, real_inner_smul_left, ort, mul_zero, neg_zero, zero_div]

theorem above (X : Space) : 0 < A.height X / A.L ↔ X ∈ RidgeFar.side p i e := by
  rw [A.mem_side, div_pos_iff_of_pos_right A.pos]

private theorem coeff (q : Fin n → ℝ) (hx : ⟪v, X⟫ = b) (j : Fin n) (k : ℕ) :
    q j / dist (chart A X) (chart A (p j)) ^ k =
      A.L ^ k * (q j / dist X (p j) ^ k) := by
  rw [distance A hx (A.f.level j), mul_pow, div_mul_eq_div_div, ← mul_div_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ A.pos.ne')]

private theorem force (hx : ⟪v, X⟫ = b) (q : Fin n → ℝ) (s t : ℝ) :
    ⟪field (chart A ∘ p) q (chart A X), pt s t⟫ =
      A.L ^ 2 * ⟪field p q X, spread A s t⟫ := by
  simp only [field, weight, sum_inner, real_inner_smul_left, mul_sum, Function.comp_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff A q hx, dot]
  ring

theorem hessian (hx : ⟪v, X⟫ = b) (off : ∀ j, X ≠ p j) (q : Fin n → ℝ) (s t : ℝ) :
    iteratedFDeriv ℝ 2 (potential q (chart A ∘ p)) (chart A X) ![pt s t, pt s t] =
      A.L ^ 3 * iteratedFDeriv ℝ 2 (potential q p) X ![spread A s t, spread A s t] := by
  have away : ∀ j, chart A X ≠ (chart A ∘ p) j :=
    fun j hj => off j ((same A hx (A.f.level j)).mp hj)
  rw [hessian_self away, hessian_self off, spread_norm, mul_sub]
  simp only [weight, Function.comp_apply, sum_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [coeff A q hx, dot]
    ring
  · refine sum_congr rfl fun j _ => ?_
    rw [coeff A q hx]
    ring

/-- A normalized configuration realizes all the original maxima on their chosen sides. -/
theorem transfer (h : Maximum p q v b X) :
    Maximum (chart A ∘ p) q normal 0 (chart A X) := by
  have root := mem_iff.mp h.1
  have away : ∀ j, chart A X ≠ (chart A ∘ p) j :=
    fun j hj => root.1 j ((same A h.2.1 (A.f.level j)).mp hj)
  refine ⟨mem_iff.mpr ⟨away, ?_⟩, flat .., ?_⟩
  · let F := field (chart A ∘ p) q (chart A X)
    have on : ⟪normal, F⟫ = 0 := by
      simp only [F, field, inner_sum, real_inner_smul_right, inner_sub_right,
        Function.comp_apply, chart, flat, sub_self, mul_zero, sum_const_zero]
    obtain ⟨s,t,he⟩ := coords on
    have hz : ⟪F, F⟫ = 0 := by
      conv_lhs => rhs; rw [he]
      unfold F
      rw [force A h.2.1, root.2, inner_zero_left, mul_zero]
    exact inner_self_eq_zero.mp hz
  intro z hz ne
  obtain ⟨s,t,rfl⟩ := coords hz
  have nz : spread A s t ≠ 0 := by
    intro eq
    have a := spread_norm A s t
    rw [eq, norm_zero, zero_pow (by decide)] at a
    exact ne (norm_eq_zero.mp (sq_eq_zero_iff.mp a.symm))
  rw [hessian A h.2.1 root.1]
  exact mul_neg_of_pos_of_neg (pow_pos A.pos _) (h.2.2 _ (spread_plane A _ _) nz)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableChart
