import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeFar

/-! # Coordinates centered on the two marks

Use the unit vector w from the second mark to the first, and u in the
direction of the chosen side. The offset is the coordinate along w.
In the plane, zero offset characterizes the perpendicular bisector.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisFrame

open DefectBasic RidgeFar Offplane.Side Finset NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {i l : Fin n} {v e X : Space} {b : ℝ}

/-- Labels other than the two marks. -/
def rest (i l : Fin n) := ({i, l} : Finset (Fin n))ᶜ

theorem mem_rest {j : Fin n} : j ∈ rest i l ↔ j ≠ i ∧ j ≠ l := by
  simp [rest]

theorem split (f : Frame p i l v e b) (F : Fin n → ℝ) :
    ∑ j, F j = F i + F l + ∑ j ∈ rest i l, F j := by
  have il : i ≠ l := fun he => f.distinct (congrArg p he)
  rw [← sum_add_sum_compl ({i, l} : Finset (Fin n)) F]
  simp only [rest, sum_insert (show i ∉ ({l} : Finset _) from by simpa using il), sum_singleton]

/-- The normalized coordinates attached to an arbitrary oriented frame. -/
structure Axes (p : Fin n → Space) (i l : Fin n) (v e : Space) (b : ℝ) where
  f : Frame p i l v e b
  o : Space
  w : Space
  u : Space
  L : ℝ
  pos : 0 < L
  left : p i = o + L • w
  right : p l = o - L • w
  unit : ‖w‖ = 1
  up : ‖u‖ = 1
  tangent : ⟪v, w⟫ = 0
  vertical : ⟪v, u⟫ = 0
  orth : ⟪u, w⟫ = 0
  align : ‖e‖ • u = e

/-- Normalization keeps the chosen orientation and uses no genericity assumptions. -/
def axes (f : Frame p i l v e b) : Axes p i l v e b where
  f := f
  o := (1 / 2 : ℝ) • (p i + p l)
  w := normalize (p i - p l)
  u := normalize e
  L := ‖p i - p l‖ / 2
  pos := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr f.distinct))
  left := by
    rw [div_eq_inv_mul ‖p i - p l‖, mul_smul, norm_smul_normalize]
    module
  right := by
    rw [div_eq_inv_mul ‖p i - p l‖, mul_smul, norm_smul_normalize]
    module
  unit := norm_normalize (sub_ne_zero.mpr f.distinct)
  up := norm_normalize f.nonzero
  tangent := by
    rw [NormedSpace.normalize, real_inner_smul_right, inner_sub_right, f.level, f.level,
      sub_self, mul_zero]
  vertical := by rw [NormedSpace.normalize, real_inner_smul_right, f.tangent, mul_zero]
  orth := by
    rw [NormedSpace.normalize, NormedSpace.normalize, real_inner_smul_left,
      real_inner_smul_right, ← neg_sub (p l),
      inner_neg_right, f.perp, neg_zero, mul_zero, mul_zero]
  align := norm_smul_normalize e

/-- Signed horizontal coordinate. -/
def Axes.offset (A : Axes p i l v e b) (X : Space) := ⟪X - A.o, A.w⟫

/-- Signed height above the line of the marks. -/
def Axes.height (A : Axes p i l v e b) (X : Space) := ⟪X - A.o, A.u⟫

/-- Parametrization of the perpendicular bisector by height. -/
def Axes.axis (A : Axes p i l v e b) (y : ℝ) := A.o + y • A.u

/-- Heights of the sites. -/
def Axes.z (A : Axes p i l v e b) (j : Fin n) := A.height (p j)

variable (A : Axes p i l v e b)

theorem Axes.u_ne : A.u ≠ 0 := by
  intro he
  have hu := A.up
  rw [he, norm_zero] at hu
  exact zero_ne_one hu

theorem Axes.mem_side (X : Space) : X ∈ side p i e ↔ 0 < A.height X := by
  change 0 < ⟪e, X - p i⟫ ↔ _
  conv_lhs => rw [← A.align]
  rw [real_inner_smul_left, A.left, ← sub_sub, inner_sub_right, real_inner_smul_right,
    A.orth, mul_zero, sub_zero, real_inner_comm]
  exact mul_pos_iff_of_pos_left (norm_pos_iff.mpr A.f.nonzero)

theorem Axes.offset_left : A.offset (p i) = A.L := by
  rw [Axes.offset, A.left, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    A.unit, one_pow, mul_one]

theorem Axes.offset_right : A.offset (p l) = -A.L := by
  rw [Axes.offset, A.right, sub_right_comm, sub_self, zero_sub, inner_neg_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, A.unit, one_pow, mul_one]

theorem Axes.dist_diff (X : Space) :
    4 * A.L * A.offset X = dist X (p l) ^ 2 - dist X (p i) ^ 2 := by
  rw [A.right, A.left, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm,
    ← sub_sub, norm_add_sq_real, norm_sub_sq_real (X - A.o), real_inner_smul_right, Axes.offset]
  ring

theorem Axes.offset_zero (h : dist X (p i) = dist X (p l)) : A.offset X = 0 := by
  have hd := A.dist_diff X
  rw [h, sub_self] at hd
  exact (mul_eq_zero.mp hd).resolve_left (mul_pos (by norm_num) A.pos).ne'

/-- Coplanarity makes zero horizontal coordinate sufficient to be on the bisector. -/
theorem Axes.on_axis (on : ⟪v, X⟫ = b) (hz : A.offset X = 0) : A.axis (A.height X) = X := by
  obtain ⟨t, rfl⟩ := place_surj A.f.unit A.f.level A.f.distinct A.f.tangent A.f.perp
    A.f.nonzero on
  have eq : place p i l e t = A.o + (-t.1 * A.L) • A.w + (t.2 * ‖e‖) • A.u := by
    rw [place, A.left, A.right, mul_smul t.2, A.align]
    module
  rw [eq] at hz ⊢
  simp only [Axes.offset, add_assoc, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, A.unit, A.orth, one_pow, mul_one, mul_zero, add_zero] at hz
  simp only [hz, zero_smul, add_zero, Axes.height, add_sub_cancel_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, A.up, one_pow, mul_one, Axes.axis]

theorem Axes.site (j : Fin n) (h : dist (p j) (p i) = dist (p j) (p l)) :
    A.axis (A.z j) = p j := A.on_axis (A.f.level j) (A.offset_zero h)

theorem Axes.axis_dist (y z : ℝ) : dist (A.axis y) (A.axis z) = |y - z| := by
  rw [Axes.axis, Axes.axis, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, A.up,
    Real.norm_eq_abs, mul_one]

theorem Axes.axis_sub (y z : ℝ) : ⟪A.axis y - A.axis z, A.u⟫ = y - z := by
  rw [Axes.axis, Axes.axis, add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_left,
    real_inner_self_eq_norm_sq, A.up, one_pow, mul_one]

theorem Axes.mark_dot (y : ℝ) :
    ⟪A.axis y - p i, A.u⟫ = y ∧ ⟪A.axis y - p l, A.u⟫ = y := by
  have ort : ⟪A.w, A.u⟫ = 0 := (real_inner_comm _ _).trans A.orth
  rw [A.left, A.right, Axes.axis]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    A.up, ort]
  constructor <;> ring

theorem Axes.mark_dist (y : ℝ) :
    dist (A.axis y) (p i) ^ 2 = A.L ^ 2 + y ^ 2 ∧
      dist (A.axis y) (p l) ^ 2 = A.L ^ 2 + y ^ 2 := by
  have hd := A.dist_diff (A.axis y)
  simp only [Axes.offset, Axes.axis, add_sub_cancel_left, real_inner_smul_left, A.orth,
    mul_zero] at hd
  have left : dist (A.axis y) (p i) ^ 2 = A.L ^ 2 + y ^ 2 := by
    rw [A.left, Axes.axis, dist_add_left, dist_eq_norm, norm_sub_sq_real,
      real_inner_smul_left, real_inner_smul_right, A.orth, norm_smul, norm_smul, A.unit, A.up,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    ring
  exact ⟨left, (sub_eq_zero.mp hd.symm).trans left⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisFrame
