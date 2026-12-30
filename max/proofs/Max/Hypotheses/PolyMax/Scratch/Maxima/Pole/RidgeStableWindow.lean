import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableCenter
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableChart

/-! # The diagonal Hessian test at a point of the bisector

Write W for the total inverse-cube weight of the unmarked sites at the
observation. At a bisector equilibrium the two diagonal tests say that W
is between explicit thresholds. Their gap is strictly positive for equal
negative marks, even if all other sites have zero strength. The weak and
strict inequalities differ only by inclusion of the endpoints.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableWindow

open Electrostatics Challenge Ridge RidgeStableUpper RidgeAxisFrame RidgeStableChart
  RidgeBoxPlane Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p P : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v e : Space} {b y : ℝ} (A : Axes p i l v e b)

/-- The combined inverse-cube weight of the unmarked sites. -/
def load (P : Fin n → Space) (q : Fin n → ℝ) (i l : Fin n) (X : Space) :=
  ∑ j ∈ rest i l, weight P q X j

/-- Lower threshold from the direction parallel to the line of the marks. -/
def low (Q y : ℝ) := 2 * Q * (2 * A.L ^ 2 - y ^ 2) / dist (A.axis y) (p i) ^ 5

/-- Upper threshold from the direction along the bisector. -/
def high (Q y : ℝ) := Q * (A.L ^ 2 - 2 * y ^ 2) / dist (A.axis y) (p i) ^ 5

theorem gap {Q : ℝ} (neg : Q < 0) (y : ℝ) : low A Q y < high A Q y := by
  have hL := A.pos
  have hr : 0 < dist (A.axis y) (p i) := by
    have hd := (A.mark_dist y).1
    exact lt_of_le_of_ne dist_nonneg fun eq => by
      rw [← eq, zero_pow (by decide : 2 ≠ 0)] at hd
      exact (show 0 < A.L ^ 2 + y ^ 2 by positivity).ne hd
  rw [low, high, ← sub_pos, ← sub_div]
  apply div_pos _ (by positivity)
  nlinarith [mul_neg_of_neg_of_pos neg (sq_pos_of_pos hL)]

private theorem axial {Z : Space} (hz : ∃ z, Z = A.axis z) (off : A.axis y ≠ Z)
    (Q s t : ℝ) :
    Q / dist (A.axis y) Z ^ 5 * ⟪A.axis y - Z, spread A s t⟫ ^ 2 =
      Q / dist (A.axis y) Z ^ 3 * t ^ 2 := by
  obtain ⟨z,rfl⟩ := hz
  have dot : ⟪A.axis y - A.axis z, A.w⟫ = 0 := by
    rw [Axes.axis, Axes.axis, add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_left,
      A.orth, mul_zero]
  have ne : y - z ≠ 0 := fun eq => off (congrArg A.axis (sub_eq_zero.mp eq))
  rw [spread, inner_add_right, real_inner_smul_right, dot, mul_zero, zero_add,
    real_inner_smul_right, A.axis_sub, A.axis_dist, mul_pow, ← sq_abs (y - z)]
  have abs := abs_ne_zero.mpr ne
  field_simp

/-- The marked frame stays fixed, while the sites P may move along the
bisector. This form allows the use of the same thresholds after dilation. -/
theorem diagonal (left : P i = p i) (right : P l = p l) (same : q l = q i)
    (sites : ∀ j ∈ rest i l, ∃ z, P j = A.axis z) (off : ∀ j, A.axis y ≠ P j)
    (s t : ℝ) :
    iteratedFDeriv ℝ 2 (potential q P) (A.axis y) ![spread A s t, spread A s t] =
      (low A (q i) y - load P q i l (A.axis y)) * s ^ 2 +
      2 * (load P q i l (A.axis y) - high A (q i) y) * t ^ 2 := by
  have rest_eq : (∑ j ∈ rest i l, q j / dist (A.axis y) (P j) ^ 5 *
      ⟪A.axis y - P j, spread A s t⟫ ^ 2) = load P q i l (A.axis y) * t ^ 2 := by
    rw [load, sum_mul]
    exact sum_congr rfl fun j hj => axial A (sites j hj) (off j) _ _ _
  have offset : A.offset (A.axis y) = 0 := by
    rw [Axes.offset, Axes.axis, add_sub_cancel_left, real_inner_smul_left, A.orth, mul_zero]
  have dot (j : Fin n) : ⟪A.axis y - p j, A.w⟫ = -A.offset (p j) := by
    rw [← sub_sub_sub_cancel_right (A.axis y) (p j) A.o, inner_sub_left]
    exact congrArg (fun x => x - A.offset (p j)) offset |>.trans (zero_sub _)
  have lhs : ⟪A.axis y - p i, spread A s t⟫ = -s * A.L + t * y := by
    rw [spread, inner_add_right, real_inner_smul_right, real_inner_smul_right, dot,
      A.offset_left, (A.mark_dot y).1]
    ring
  have rhs : ⟪A.axis y - p l, spread A s t⟫ = s * A.L + t * y := by
    rw [spread, inner_add_right, real_inner_smul_right, real_inner_smul_right, dot,
      A.offset_right, neg_neg, (A.mark_dot y).2]
  obtain ⟨radius,eq⟩ := A.mark_dist y
  have equal := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (eq.trans radius.symm)
  have nz := dist_ne_zero.mpr ((off i).trans_eq left)
  rw [Offplane.hessian_self off, spread_norm, pt_norm, RidgeAxisFrame.split A.f, rest_eq,
    RidgeAxisFrame.split A.f (weight P q (A.axis y)), weight, weight, left, right, same,
    lhs, rhs, equal, low, high]
  change _ - (_ + load P q i l (A.axis y)) * _ = _
  field_simp
  linear_combination 2 * q i * (s ^ 2 + t ^ 2) * -radius

/-- The two directional tests at a weak point include the endpoints. -/
theorem closed (same : q l = q i) (sites : RidgeAxis.Bisected p i l)
    (weak : Weak p q v b (A.axis y)) :
    low A (q i) y ≤ load p q i l (A.axis y) ∧ load p q i l (A.axis y) ≤ high A (q i) y := by
  have hz (j : Fin n) (hj : j ∈ rest i l) : ∃ z, p j = A.axis z :=
    ⟨_,(A.site j (sites.rest hj)).symm⟩
  have test (s t : ℝ) := weak.down _ (spread_plane A s t)
  have h1 := test 1 0
  have h2 := test 0 1
  have eq := diagonal A rfl rfl same hz (mem_iff.mp weak.eq).1
  rw [eq] at h1 h2
  constructor <;> linarith

private theorem span {u : Space} (hu : ⟪v, u⟫ = 0) : ∃ s t, u = spread A s t := by
  have origin := A.f.level i
  rw [A.left, inner_add_right, real_inner_smul_right, A.tangent, mul_zero, add_zero] at origin
  have on : ⟪v, A.o + u⟫ = b := by rw [inner_add_right, origin, hu, add_zero]
  exact ⟨_,_,(add_left_cancel (recover A on)).symm⟩

/-- The open interval gives a genuine planar maximum at an equilibrium. -/
theorem strict (left : P i = p i) (right : P l = p l) (same : q l = q i)
    (sites : ∀ j ∈ rest i l, ∃ z, P j = A.axis z)
    (root : A.axis y ∈ equilibria q P) (on : ⟪v, A.axis y⟫ = b)
    (lo : low A (q i) y < load P q i l (A.axis y))
    (hi : load P q i l (A.axis y) < high A (q i) y) : Maximum P q v b (A.axis y) := by
  refine ⟨root,on,?_⟩
  intro u hu ne
  obtain ⟨s,t,rfl⟩ := span A hu
  rw [diagonal A left right same sites (mem_iff.mp root).1]
  have h1 := sub_neg.mpr lo
  have h2 := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) (sub_neg.mpr hi)
  by_cases hs : s = 0
  · have ht : t ≠ 0 := fun he => ne (by simp [spread,hs,he])
    simpa [hs] using mul_neg_of_neg_of_pos h2 (sq_pos_of_ne_zero ht)
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos h1 (sq_pos_of_ne_zero hs))
    (mul_nonpos_of_nonpos_of_nonneg h2.le (sq_nonneg _))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableWindow
